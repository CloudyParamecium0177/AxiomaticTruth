import PropSnd.NumeralRule.NativeLowStep
import PropSnd.NumeralRule.FinitePAProofEmpty
import PropSnd.NumeralRule.NativeNegPR
import PropSnd.NumeralRule.NamedFormulaProgram

/-! Inherited rank implication, compiled by an internal fold of actual
native ordinary derivations. All rank, offset, premise-list and sentence
inputs can be nonstandard. -/
namespace PropSnd.NumeralRule.NativeRankMono
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code NamedEncode FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxRecDepth 3500
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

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

private def encodedAtP (base : Semisentence ℒₒᵣ 2) : Program :=
  .call encodeFormulaP (Internal.atProgram base)

private theorem encodedAtP_eval (base : Semisentence ℒₒᵣ 2) (i K w : V) :
    (encodedAtP base).eval ⟪i,K,w⟫ = encodeFormula (Internal.atCode base i K w) := by
  simp [encodedAtP,encodeFormulaP_exact,Internal.atCode]

private def seedNegP (base : Semisentence ℒₒᵣ 2) : Program :=
  .call nativeNegProgram (encodedAtP base)

private def expSuccP (base : Semisentence ℒₒᵣ 2) (offset : Program) : Program :=
  .call (encodedAtP base)
    (.pair (.plus (.fst Program.par) offset) (.snd Program.par))

/-- Input ⟪offset,i,K,w⟫. Intermediate sequent keeps a fixed negative
literal for rank i, while the positive literal moves one level per step. -/
def monoCoreP (base : Semisentence ℒₒᵣ 2) : Program :=
  .recN (.call NativeLow.seedP (.pair (encodedAtP base) (seedNegP base)))
    (inheritP (expSuccP base Program.k) (NativeLow.rightP (expSuccP base (.plus Program.k .one)))
      (.call (seedNegP base) Program.par) Program.acc)

private theorem encodedOr (p q : V) :
    encodeFormula (Code.or p q) = qqOr (encodeFormula p) (encodeFormula q) := by
  change encodeFormula (Code.neg (Code.and (Code.neg p) (Code.neg q))) = _
  simp [encodeFormula,encodeComplement,formulaPair_neg,formulaPair_and]

private theorem next_is_or (base : Semisentence ℒₒᵣ 2) (i K w : V) :
    ∃ c, IsFormula ℒₒᵣ c ∧
      encodeFormula (Internal.atCode base (i+1) K w) =
        qqOr (encodeFormula (Internal.atCode base i K w)) c := by
  let c₀ := Code.replace 0 (Code.num w) (Internal.critical base K (Internal.template base i K))
  have he : Internal.atCode base (i+1) K w = Code.or (Internal.atCode base i K w) c₀ := by
    simp [Internal.atCode,Internal.template_succ,Code.sub_or,c₀]
  exact ⟨encodeFormula c₀,(encode_signed _).1, by rw [he,encodedOr]⟩

set_option maxHeartbeats 1400000 in
attribute [local irreducible] monoCoreP nativeNegProgram encodeFormulaP in
theorem monoCoreP_checked (base : Semisentence ℒₒᵣ 2) (j i K w : V) :
    PA.DerivationOf ((monoCoreP base).eval ⟪j,i,K,w⟫)
      (tw (encodeFormula (Internal.atCode base (i+j) K w))
        (neg ℒₒᵣ (encodeFormula (Internal.atCode base i K w)))) := by
  let A := encodeFormula (Internal.atCode base i K w)
  let n := neg ℒₒᵣ A
  have hA : IsFormula ℒₒᵣ A := (encode_signed _).1
  have hn : IsFormula ℒₒᵣ n := hA.neg
  have en : nativeNegProgram.eval (encodeFormula (Internal.atCode base i K w)) =
      neg ℒₒᵣ (encodeFormula (Internal.atCode base i K w)) :=
    nativeNegCode_exact hA.isUFormula
  induction j using paInd
  · let f : V → V := fun j => (monoCoreP base).eval ⟪j,i,K,w⟫
    let q : V → V := fun j => (encodedAtP base).eval ⟪i+j,K,w⟫
    have f0 : Language.DefinableFunction₁ ℒₒᵣ ((monoCoreP base).eval : V → V) :=
      FirstOrder.DefinedFunction.to_definable (φ := (monoCoreP base).graph.val)
        ⟨((monoCoreP base).impl (V:=V)).spec.df⟩
    have q0 : Language.DefinableFunction₁ ℒₒᵣ ((encodedAtP base).eval : V → V) :=
      FirstOrder.DefinedFunction.to_definable (φ := (encodedAtP base).graph.val)
        ⟨((encodedAtP base).impl (V:=V)).spec.df⟩
    letI := f0
    letI := q0
    have pf : Language.DefinableFunction₁ ℒₒᵣ (fun j : V => ⟪j,i,K,w⟫) := by arith_def
    have pq : Language.DefinableFunction₁ ℒₒᵣ (fun j : V => ⟪i+j,K,w⟫) := by arith_def
    have fD : Language.DefinableFunction₁ ℒₒᵣ f :=
      Language.DefinableFunction₁.comp (F := (monoCoreP base).eval) pf
    have qD : Language.DefinableFunction₁ ℒₒᵣ q :=
      Language.DefinableFunction₁.comp (F := (encodedAtP base).eval) pq
    letI : Language.DefinableFunction₂ ℒₒᵣ (tw (V:=V)) := by unfold tw; arith_def
    have hS : Language.DefinableFunction₁ ℒₒᵣ (fun j : V => tw (q j) n) :=
      Language.DefinableFunction₂.comp (F := tw) qD (Language.DefinableFunction.const n)
    simpa only [f,q,encodedAtP_eval] using
      (Language.DefinableRel.comp (P := PA.DerivationOf) fD hS)
  case z =>
    have e : (monoCoreP base).eval ⟪(0:V),i,K,w⟫ = axL (tw A n) A := by
      simp [monoCoreP,seedNegP,encodedAtP_eval,A,n,en]
      rfl
    rw [e,add_zero]
    change PA.DerivationOf (axL (tw A n) A) (tw A n)
    exact ⟨by simp,Theory.Derivation.axL (by simp [tw,hA,hn]) (by simp [tw]) (by simp [tw,n])⟩
  case step j ih =>
    let p := encodeFormula (Internal.atCode base (i+j) K w)
    let q := encodeFormula (Internal.atCode base (i+(j+1)) K w)
    obtain ⟨c,hc,hqc⟩ := next_is_or base (i+j) K w
    have hq : q = qqOr p c := by simpa [q,p,add_assoc] using hqc
    have ed : π₂ (π₂ (q-1)) = c := by simp [hq,qqOr]
    have es : (monoCoreP base).eval ⟪j+1,i,K,w⟫ =
        inherit p c n ((monoCoreP base).eval ⟪j,i,K,w⟫) := by
      simp [monoCoreP,Program.eval_rec_succ,inheritP_eval,expSuccP,Program.k,Program.par,
        Program.acc,seedNegP,encodedAtP_eval,en,p,q,n,A,ed]
    rw [es,show encodeFormula (Internal.atCode base (i+(j+1)) K w) = q from rfl,hq]
    exact inherit_checked (encode_signed _).1 hc hn ih

/-- Input ⟪offset,i,K,w⟫; produces literal P_i(w) → P_(i+offset)(w). -/
def rankMonoP (base : Semisentence ℒₒᵣ 2) : Program :=
  let D := Program.snd .arg
  let lo := Program.call (encodedAtP base) D
  let hi := Program.call (encodedAtP base)
    (.pair (.plus (.fst D) (.fst .arg)) (.snd D))
  NativeLow.finishP (.call nativeNegProgram lo) hi (monoCoreP base)

theorem rankMonoP_primrec (base : Semisentence ℒₒᵣ 2) :
    Primrec (Native.run (rankMonoP base)) := Native.run_primrec _

theorem rankMonoP_checked (base : Semisentence ℒₒᵣ 2) (j i K w : V) :
    Proof 0 ((rankMonoP base).eval ⟪j,i,K,w⟫)
      (encodeFormula (Code.imp (Internal.atCode base i K w) (Internal.atCode base (i+j) K w))) := by
  let lo := encodeFormula (Internal.atCode base i K w)
  let hi := encodeFormula (Internal.atCode base (i+j) K w)
  let n := neg ℒₒᵣ lo
  let D := (monoCoreP base).eval ⟪j,i,K,w⟫
  have hlo : IsFormula ℒₒᵣ lo := (encode_signed _).1
  have hhi : IsFormula ℒₒᵣ hi := (encode_signed _).1
  have h0 : PA.DerivationOf D (insert hi (insert n (∅:V))) := monoCoreP_checked base j i K w
  have h1 : PA.DerivationOf D (insert n (insert hi (∅:V))) := by
    have he : insert hi (insert n (∅:V)) = insert n (insert hi (∅:V)) :=
      mem_ext (by intro x; simp [or_comm])
    exact he ▸ h0
  have hh := NativeLow.finish_code hlo.neg hhi h1
  have en : nativeNegProgram.eval (encodeFormula (Internal.atCode base i K w)) =
      neg ℒₒᵣ (encodeFormula (Internal.atCode base i K w)) := nativeNegCode_exact hlo.isUFormula
  have e : (rankMonoP base).eval ⟪j,i,K,w⟫ = NativeLow.finish n hi D := by
    simp [rankMonoP,encodedAtP_eval,en,n,lo,hi,D]
  rw [e,encode_imp,(encode_signed _).2.2,proof_empty]
  exact hh

private def namedAtLo (base : Semisentence ℒₒᵣ 2) : Program := .call (Internal.atProgram base) (.snd .arg)

private def namedAtHi (base : Semisentence ℒₒᵣ 2) : Program :=
  let d := Program.snd .arg
  .call (Internal.atProgram base) (.pair (.plus (.fst d) (.fst .arg)) (.snd d))

def rankMonoTargetP (base : Semisentence ℒₒᵣ 2) : Program :=
  .call encodeFormulaP (.imp (namedAtLo base) (namedAtHi base))

theorem rankMonoTargetP_exact (base : Semisentence ℒₒᵣ 2) (j i K w : V) :
    (rankMonoTargetP base).eval ⟪j,i,K,w⟫ =
      encodeFormula (Code.imp (Internal.atCode base i K w) (Internal.atCode base (i+j) K w)) := by
  simp [rankMonoTargetP,namedAtLo,namedAtHi,encodeFormulaP_exact,Internal.atCode]

def rankMonoVerification (base : Semisentence ℒₒᵣ 2) : Sentence ℒₒᵣ :=
  “∀ j i K w, ∃ s t u d f, !pairDef s K w ∧ !pairDef t i s ∧ !pairDef u j t ∧
    !((rankMonoP base).graph) d u ∧ !((rankMonoTargetP base).graph) f u ∧
      !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] rankMonoP rankMonoTargetP in
theorem paVerifiesRankMono (base : Semisentence ℒₒᵣ 2) : PA ⊢ rankMonoVerification base := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [rankMonoVerification,models_iff,(Program.impl _).spec.iff]
  intro j i K w
  change PA.Proof ((rankMonoP base).eval ⟪j,i,K,w⟫) ((rankMonoTargetP base).eval ⟪j,i,K,w⟫)
  rw [rankMonoTargetP_exact]
  exact (proof_empty _ _).mp (rankMonoP_checked base j i K w)

end
end PropSnd.NumeralRule.NativeRankMono
