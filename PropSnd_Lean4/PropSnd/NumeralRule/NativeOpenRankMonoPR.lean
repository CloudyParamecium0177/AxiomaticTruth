import PropSnd.NumeralRule.NativeLowStep
import PropSnd.NumeralRule.NativeUniversalIntroPR
import PropSnd.NumeralRule.NamedFormulaProgram
import PropSnd.NumeralRule.WitnessTupleActualPrepend

/-! Open inherited-rank proof code: the entire argument remains bound at
the end. In particular this does not infer open statements from separate
PA checker witnesses for numeral instances. -/
namespace PropSnd.NumeralRule.NativeOpenRankMono
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode FinitePAProof
open NativeAbstraction NativeOpen
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 700000

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private def tw (p n : V) := insert p (insert n (∅:V))
private def orP (p q : Program) := Program.plus (.pair (.constant 5) (.pair p q)) .one

/-- One actual inherited-rank derivation step, at the right disjunct c. -/
def inherit (p c n d : V) : V :=
  let C := tw (qqOr p c) n
  orIntro C p c (wkRule (insert p (insert c C)) d)

theorem inherit_checked {p c n d : V}
    (hp : IsFormula ℒₒᵣ p) (hc : IsFormula ℒₒᵣ c) (hn : IsFormula ℒₒᵣ n)
    (hd : PA.DerivationOf d (tw p n)) :
    PA.DerivationOf (inherit p c n d) (tw (qqOr p c) n) := by
  let C := tw (qqOr p c) n
  have hC : IsFormulaSet ℒₒᵣ C := by simp [C,tw,hp,hc,hn]
  have hW : IsFormulaSet ℒₒᵣ (insert p (insert c C)) := by simp [hp,hc,hC]
  have hs : tw p n ⊆ insert p (insert c C) := by
    intro x hx
    simp [tw,C] at hx ⊢
    tauto
  have hD : PA.DerivationOf (wkRule (insert p (insert c C)) d) (insert p (insert c C)) :=
    ⟨by simp,Theory.Derivation.wkRule hW hs hd⟩
  exact ⟨by simp [inherit],Theory.Derivation.orIntro (by simp [tw]) hD⟩

private def inheritP (p c n d : Program) : Program :=
  let C := Program.ins (orP p c) (.ins n .zero)
  let D := Program.plus (.pair (.ins p (.ins c C)) (.pair (.constant 6) d)) .one
  .plus (.pair C (.pair (.constant 3) (.pair p (.pair c D)))) .one

private theorem inheritP_eval (p c n d : Program) (x : V) :
    (inheritP p c n d).eval x = inherit (p.eval x) (c.eval x) (n.eval x) (d.eval x) := by
  simp [inheritP,orP,inherit,tw,qqOr,orIntro,wkRule,←emptyset_def]


def rankMatrix (base : Semisentence ℒₒᵣ 2) (i K : V) : F V 1 :=
  oneMatrix 0 (Internal.template base i K)

def rankOpen (base : Semisentence ℒₒᵣ 2) (i K : V) : F V 0 :=
  (rankMatrix base i K).free

private def qBodyP (p : Program) : Program := .snd (.minus p .one)

def rankMatrixP (base : Semisentence ℒₒᵣ 2) : Program :=
  qBodyP (.call encodeFormulaP (.allQ .zero (Internal.templateProgram base)))

theorem rankMatrixP_eval (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (rankMatrixP base).eval ⟪i,K⟫ = (rankMatrix base i K).val := by
  simp [rankMatrixP,qBodyP,encodeFormulaP_exact,encodeFormula,formulaPair_allQ,
    Internal.template,rankMatrix,oneMatrix,qqAll]

private def rankOpenP (base : Semisentence ℒₒᵣ 2) : Program :=
  .call freeP (rankMatrixP base)

private theorem rankOpenP_eval (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (rankOpenP base).eval ⟪i,K⟫ = (rankOpen base i K).val := by
  have hM : IsSemiformula ℒₒᵣ 1 (rankMatrix base i K).val := by exact_mod_cast (rankMatrix base i K).isSemiformula
  simp only [rankOpenP,Program.eval_call,rankMatrixP_eval,freeP_exact hM]
  rfl

private def rankNegP (base : Semisentence ℒₒᵣ 2) : Program :=
  .call nativeNegProgram (rankOpenP base)

private def openSuccP (base : Semisentence ℒₒᵣ 2) (offset : Program) : Program :=
  .call (rankOpenP base) (.pair (.plus (.fst Program.par) offset) (.snd Program.par))

def openCoreP (base : Semisentence ℒₒᵣ 2) : Program :=
  .recN (.call NativeLow.seedP (.pair (rankOpenP base) (rankNegP base)))
    (inheritP (openSuccP base Program.k) (NativeLow.rightP (openSuccP base (.plus Program.k .one)))
      (.call (rankNegP base) Program.par) Program.acc)

private theorem matrix_disj (p q : V) :
    oneMatrix 0 (Code.or p q) = ((oneMatrix 0 p) ⋎ (oneMatrix 0 q) : F V 1) := by
  apply Bootstrapping.Semiformula.ext
  have he : encodeFormula (Code.or p q) = qqOr (encodeFormula p) (encodeFormula q) := by
    change encodeFormula (Code.neg (Code.and (Code.neg p) (Code.neg q))) = _
    simp [encodeFormula,encodeComplement,formulaPair_neg,formulaPair_and]
  simp only [oneMatrix,he,Bootstrapping.Semiformula.val_or]
  exact abstractFree_or _ _ (encode_signed p).1.isUFormula (encode_signed q).1.isUFormula

private theorem next_is_or (base : Semisentence ℒₒᵣ 2) (i K : V) :
    ∃ c, IsFormula ℒₒᵣ c ∧ (rankOpen base (i+1) K).val =
      qqOr (rankOpen base i K).val c := by
  let C := oneMatrix 0 (Internal.critical base K (Internal.template base i K))
  refine ⟨C.free.val,C.free.isSemiformula,?_⟩
  simp [rankOpen,rankMatrix,Internal.template_succ,matrix_disj,
    Bootstrapping.Semiformula.free,C]

set_option maxHeartbeats 1400000 in
attribute [local irreducible] openCoreP nativeNegProgram rankMatrixP in
theorem openCoreP_checked (base : Semisentence ℒₒᵣ 2) (j i K : V) :
    PA.DerivationOf ((openCoreP base).eval ⟪j,i,K⟫)
      (tw ((rankOpen base (i+j) K).val)
        (neg ℒₒᵣ ((rankOpen base i K).val))) := by
  let A := (rankOpen base i K).val
  let n := neg ℒₒᵣ A
  have hA : IsFormula ℒₒᵣ A := (rankOpen base i K).isSemiformula
  have hn : IsFormula ℒₒᵣ n := hA.neg
  have en : nativeNegProgram.eval ((rankOpen base i K).val) =
      neg ℒₒᵣ ((rankOpen base i K).val) :=
    nativeNegCode_exact hA.isUFormula
  induction j using paInd
  · let f : V → V := fun j => (openCoreP base).eval ⟪j,i,K⟫
    let q : V → V := fun j => (rankOpenP base).eval ⟪i+j,K⟫
    have f0 : Language.DefinableFunction₁ ℒₒᵣ ((openCoreP base).eval : V → V) :=
      FirstOrder.DefinedFunction.to_definable (φ := (openCoreP base).graph.val)
        ⟨((openCoreP base).impl (V:=V)).spec.df⟩
    have q0 : Language.DefinableFunction₁ ℒₒᵣ ((rankOpenP base).eval : V → V) :=
      FirstOrder.DefinedFunction.to_definable (φ := (rankOpenP base).graph.val)
        ⟨((rankOpenP base).impl (V:=V)).spec.df⟩
    letI := f0
    letI := q0
    have pf : Language.DefinableFunction₁ ℒₒᵣ (fun j : V => ⟪j,i,K⟫) := by arith_def
    have pq : Language.DefinableFunction₁ ℒₒᵣ (fun j : V => ⟪i+j,K⟫) := by arith_def
    have fD : Language.DefinableFunction₁ ℒₒᵣ f :=
      Language.DefinableFunction₁.comp (F := (openCoreP base).eval) pf
    have qD : Language.DefinableFunction₁ ℒₒᵣ q :=
      Language.DefinableFunction₁.comp (F := (rankOpenP base).eval) pq
    letI : Language.DefinableFunction₂ ℒₒᵣ (tw (V:=V)) := by unfold tw; arith_def
    have hS : Language.DefinableFunction₁ ℒₒᵣ (fun j : V => tw (q j) n) :=
      Language.DefinableFunction₂.comp (F := tw) qD (Language.DefinableFunction.const n)
    simpa only [f,q,rankOpenP_eval] using
      (Language.DefinableRel.comp (P := PA.DerivationOf) fD hS)
  case z =>
    have e : (openCoreP base).eval ⟪(0:V),i,K⟫ = axL (tw A n) A := by
      simp [openCoreP,rankNegP,rankOpenP_eval,A,n,en]
      rfl
    rw [e,add_zero]
    change PA.DerivationOf (axL (tw A n) A) (tw A n)
    exact ⟨by simp,Theory.Derivation.axL (by simp [tw,hA,hn]) (by simp [tw]) (by simp [tw,n])⟩
  case step j ih =>
    let p := (rankOpen base (i+j) K).val
    let q := (rankOpen base (i+(j+1)) K).val
    obtain ⟨c,hc,hqc⟩ := next_is_or base (i+j) K
    have hq : q = qqOr p c := by simpa [q,p,add_assoc] using hqc
    have ed : π₂ (π₂ (q-1)) = c := by simp [hq,qqOr]
    have es : (openCoreP base).eval ⟪j+1,i,K⟫ =
        inherit p c n ((openCoreP base).eval ⟪j,i,K⟫) := by
      simp [openCoreP,Program.eval_rec_succ,inheritP_eval,openSuccP,Program.k,Program.par,
        Program.acc,rankNegP,rankOpenP_eval,en,p,q,n,A,ed]
    rw [es,show (rankOpen base (i+(j+1)) K).val = q from rfl,hq]
    exact inherit_checked (rankOpen base (i+j) K).isSemiformula hc hn ih


open Program in
def openProofP (base : Semisentence ℒₒᵣ 2) : Program :=
  let D := Program.snd .arg
  let lo := .call (rankOpenP base) D
  let hi := .call (rankOpenP base) (.pair (.plus (.fst D) (.fst .arg)) (.snd D))
  NativeLow.finishP (.call nativeNegProgram lo) hi (openCoreP base)

private theorem openProofP_checked (base : Semisentence ℒₒᵣ 2) (j i K : V) :
    Proof 0 ((openProofP base).eval ⟪j,i,K⟫)
      (qqOr (neg ℒₒᵣ (rankOpen base i K).val) (rankOpen base (i+j) K).val) := by
  let lo := (rankOpen base i K).val
  let hi := (rankOpen base (i+j) K).val
  let n := neg ℒₒᵣ lo
  let D := (openCoreP base).eval ⟪j,i,K⟫
  have hlo : IsFormula ℒₒᵣ lo := (rankOpen base i K).isSemiformula
  have hhi : IsFormula ℒₒᵣ hi := (rankOpen base (i+j) K).isSemiformula
  have h0 : PA.DerivationOf D (insert hi (insert n (∅:V))) := openCoreP_checked base j i K
  have h1 : PA.DerivationOf D (insert n (insert hi (∅:V))) := by
    have he : insert hi (insert n (∅:V)) = insert n (insert hi (∅:V)) :=
      mem_ext (by intro x; simp [or_comm])
    exact he ▸ h0
  have hh := NativeLow.finish_code hlo.neg hhi h1
  have en : nativeNegProgram.eval (rankOpen base i K).val = neg ℒₒᵣ (rankOpen base i K).val :=
    nativeNegCode_exact hlo.isUFormula
  have e : (openProofP base).eval ⟪j,i,K⟫ = NativeLow.finish n hi D := by
    simp [openProofP,rankOpenP_eval,en,n,lo,hi,D]
  rw [e,proof_empty]
  exact hh

private def nativeImpP (p q : Program) : Program :=
  .plus (.pair (.constant 5) (.pair (.call nativeNegProgram p) q)) .one

private def implicationBodyP (base : Semisentence ℒₒᵣ 2) : Program :=
  let D := Program.snd .arg
  let lo := Program.call (rankMatrixP base) D
  let hi := Program.call (rankMatrixP base) (.pair (.plus (.fst D) (.fst .arg)) (.snd D))
  nativeImpP lo hi

/-- Input ⟪offset,i,K⟫; returns proof of ∀u (P_i(K,u) → P_(i+offset)(K,u)). -/
def openRankMonoP (base : Semisentence ℒₒᵣ 2) : Program :=
  .call nativeAllIntroP (.pair (implicationBodyP base) (openProofP base))

theorem openRankMonoP_primrec (base : Semisentence ℒₒᵣ 2) :
    Primrec (Native.run (openRankMonoP base)) := Native.run_primrec _

private theorem implicationBody_exact (base : Semisentence ℒₒᵣ 2) (j i K : V) :
    (implicationBodyP base).eval ⟪j,i,K⟫ =
      (rankMatrix base i K ➝ rankMatrix base (i+j) K).val := by
  have en : nativeNegProgram.eval (rankMatrix base i K).val =
      neg ℒₒᵣ (rankMatrix base i K).val :=
    nativeNegCode_exact (rankMatrix base i K).isSemiformula.isUFormula
  simp [implicationBodyP,rankMatrixP_eval,nativeImpP,en,Bootstrapping.Semiformula.imp_def,qqOr]

attribute [local irreducible] openRankMonoP nativeAllIntroP openProofP in
theorem openRankMonoP_checked (base : Semisentence ℒₒᵣ 2) (j i K : V) :
    Proof 0 ((openRankMonoP base).eval ⟪j,i,K⟫)
      ((∀' (rankMatrix base i K ➝ rankMatrix base (i+j) K)) : F V 0).val := by
  let B : F V 1 := rankMatrix base i K ➝ rankMatrix base (i+j) K
  have hb : IsSemiformula ℒₒᵣ 1 B.val := by exact_mod_cast B.isSemiformula
  have ef : B.free.val = qqOr (neg ℒₒᵣ (rankOpen base i K).val)
      (rankOpen base (i+j) K).val := by
    simp [B,rankOpen,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.imp_def]
  have H := openProofP_checked base j i K
  have HB : Proof 0 ((openProofP base).eval ⟪j,i,K⟫) (free ℒₒᵣ B.val) := by
    change Proof 0 _ B.free.val
    rw [ef]
    exact H
  have HE : (openRankMonoP base).eval ⟪j,i,K⟫ = nativeAllIntroP.eval ⟪B.val,(openProofP base).eval ⟪j,i,K⟫⟫ := by
    simp only [openRankMonoP,Program.eval_call,Program.eval_pair,implicationBody_exact,B]
  rw [HE]
  exact nativeAllIntroP_ok hb HB

def openRankMonoTargetP (base : Semisentence ℒₒᵣ 2) : Program :=
  .call nativeAllTargetP (implicationBodyP base)

theorem openRankMonoTargetP_exact (base : Semisentence ℒₒᵣ 2) (j i K : V) :
    (openRankMonoTargetP base).eval ⟪j,i,K⟫ =
      ((∀' (rankMatrix base i K ➝ rankMatrix base (i+j) K)) : F V 0).val := by
  simp only [openRankMonoTargetP,Program.eval_call,implicationBody_exact,nativeAllTargetP_exact]
  rfl

def openRankMonoVerification (base : Semisentence ℒₒᵣ 2) : Sentence ℒₒᵣ :=
  “∀ j i K, ∃ t u d f, !pairDef u i K ∧ !pairDef t j u ∧
    !((openRankMonoP base).graph) d t ∧ !((openRankMonoTargetP base).graph) f t ∧
      !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] openRankMonoP openRankMonoTargetP in
theorem paVerifiesOpenRankMono (base : Semisentence ℒₒᵣ 2) : PA ⊢ openRankMonoVerification base := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [openRankMonoVerification,models_iff,(Program.impl _).spec.iff]
  intro j i K
  change PA.Proof ((openRankMonoP base).eval ⟪j,i,K⟫) ((openRankMonoTargetP base).eval ⟪j,i,K⟫)
  rw [openRankMonoTargetP_exact]
  exact (proof_empty _ _).mp (openRankMonoP_checked base j i K)

end
end PropSnd.NumeralRule.NativeOpenRankMono
