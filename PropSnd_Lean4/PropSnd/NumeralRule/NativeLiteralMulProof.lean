import PropSnd.NumeralRule.NativeLiteralAddProof
import PropSnd.NumeralRule.NativeFourBinderSpecialize
namespace PropSnd.NumeralRule.NativeLiteralMulProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NativeProofNumeralSpecialize FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def Base : Sentence ℒₒᵣ := “∀ x, x * 0 = 0”
private def Step : Sentence ℒₒᵣ := “∀ x y z w, x * y = z → z + x = w → x * (y+1) = w”

private theorem paBase : (𝗣𝗔 : ArithmeticTheory) ⊢ Base := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [Base,models_iff]
private theorem paStep : (𝗣𝗔 : ArithmeticTheory) ⊢ Step := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [Step,models_iff,mul_add]

set_option maxHeartbeats 1200000

private def B : F V 1 :=
  let x : Bootstrapping.Semiterm V ℒₒᵣ 1 := Bootstrapping.Semiterm.bvar 0
  let z : Bootstrapping.Semiterm V ℒₒᵣ 1 := 𝕹 (0:V)
  x * z ≐ z
private def S : F V 4 :=
  let x : Bootstrapping.Semiterm V ℒₒᵣ 4 := Bootstrapping.Semiterm.bvar 3
  let y : Bootstrapping.Semiterm V ℒₒᵣ 4 := Bootstrapping.Semiterm.bvar 2
  let z : Bootstrapping.Semiterm V ℒₒᵣ 4 := Bootstrapping.Semiterm.bvar 1
  let w : Bootstrapping.Semiterm V ℒₒᵣ 4 := Bootstrapping.Semiterm.bvar 0
  let o : Bootstrapping.Semiterm V ℒₒᵣ 4 := 𝕹 (1:V)
  (x*y ≐ z) ➝ ((z+x ≐ w) ➝ (x*(y+o) ≐ w))

private theorem baseQuote : (⌜Base⌝ : V) = (∀' (B (V:=V))).val := by
  simp [Base,B,FirstOrder.Sentence.quote_eq]
private theorem stepQuote : (⌜Step⌝ : V) = (∀' ∀' ∀' ∀' (S (V:=V))).val := by
  simp [Step,S,FirstOrder.Sentence.quote_eq]

private def baseNat : Nat := ⌜paBase.get⌝
private def baseFormNat : Nat := ⌜Base⌝
private def stepNat : Nat := ⌜paStep.get⌝
private def stepFormNat : Nat := ⌜Step⌝

private theorem paNative {σ : Sentence ℒₒᵣ} (h : (𝗣𝗔 : ArithmeticTheory) ⊢ σ) :
    Proof 0 (↑(⌜h.get⌝ : Nat) : V) (⌜σ⌝ : V) := by
  rw [proof_empty,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) h.get

private def pn (p : Program) : Program := .call NamedEncode.encodeTermProgram (.num p)
private theorem pn_exact (p : Program) (e : V) : (pn p).eval e = successorNumeral (p.eval e) := by
  simpa [pn,Program.num,Program.shift,Program.loop,Code.num,Code.shift,NamedEncode.encodeTerm] using
    NamedEncode.encode_numeral (p.eval e)
private def adj (a b : Program) : Program := .plus (.pair a b) .one
private def cpair (t u : Program) : Program := adj t (adj u .zero)
private def tar (a b : Program) : Program :=
  let x := pn a
  let y := pn b
  let z := pn (.times a b)
  let sum := .plus (.pair (.constant 2) (.pair (.constant 2) (.pair (.constant mulIndex) (cpair x y)))) .one
  .plus (.pair (.constant 0) (.pair (.constant 2) (.pair (.constant eqIndex) (cpair sum z)))) .one

def target (a b : V) : V := qqEQ (qqMul (successorNumeral a) (successorNumeral b))
  (successorNumeral (a*b))

private theorem tar_exact (a b : Program) (e : V) : (tar a b).eval e = target (a.eval e) (b.eval e) := by
  simp [target,tar,pn_exact,adj,cpair,adjoin_def,qqMul,qqEQ,qqFunc,qqRel]

private def initial : Program := .fst (.call specializeState
  (.pair (.pair (.constant baseNat) (.constant baseFormNat)) .arg))

private theorem initial_ok (a : V) : Proof 0 (initial.eval a) (target a 0) := by
  have hNat : (baseFormNat : V) = (∀' (B (V:=V))).val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) Base).trans baseQuote
  have hd : Proof 0 (baseNat : V) (∀' (B (V:=V))).val := by
    rw [←baseQuote]
    exact paNative paBase
  have H := specializeState_checked a
    (show IsSemiformula (ℒₒᵣ : Language) (1:V) (B (V:=V)).val from by simpa only [Nat.cast_one] using (B (V:=V)).isSemiformula)
    hd
  have e : (B.subst ![SNum a]).val = target a 0 := by
    simp [B,target,SNum,successorNumeral_zero]
  simp only [initial,Program.eval_fst,Program.eval_call,Program.eval_pair,Program.eval_constant,Program.eval_arg]
  rw [hNat]
  have hp := H.2
  rw [H.1] at hp
  change Proof 0 _ (B.subst ![SNum a]).val at hp
  exact e ▸ hp


private def stepCert (a b c d : Program) : Program :=
  .fst (.call (binderFold 4) (.pair (.pair (.constant stepNat) (.constant stepFormNat))
    (adj a (adj b (adj c (adj d .zero))))))

private theorem cert_ok (a b : V) :
    Proof 0 ((stepCert (.fst .arg) (.snd .arg) (.times (.fst .arg) (.snd .arg))
      (.plus (.times (.fst .arg) (.snd .arg)) (.fst .arg))).eval ⟪a,b⟫)
      (neg ℒₒᵣ (target a b) ^⋎
        (neg ℒₒᵣ (NativeLiteralAddProof.target (a*b) a) ^⋎ target a (b+1))) := by
  have hNat : (stepFormNat : V) = (∀' ∀' ∀' ∀' (S (V:=V))).val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) Step).trans stepQuote
  have hd : Proof 0 (stepNat : V) (∀' ∀' ∀' ∀' (S (V:=V))).val := by
    rw [←stepQuote]
    exact paNative paStep
  have hp : Prefix 4 (∀' ∀' ∀' ∀' (S (V:=V))).val :=
    .succ (.succ (.succ (.succ (.zero (S (V:=V)).isSemiformula.isUFormula))))
  simp only [stepCert,Program.eval_fst,Program.eval_snd,Program.eval_call,Program.eval_pair,
    Program.eval_constant,Program.eval_arg,pi₁_pair,pi₂_pair,adj,Program.eval_plus,
    Program.eval_times,Program.eval_one,Program.eval_zero,←adjoin_def]
  rw [hNat]
  have h0 := binderFold_checked (0:V) 4 _ _ (?[a,b,a*b,a*b+a]:V) hp hd
  rw [binderFold_four_target] at h0
  have qa := (successorNumeral_closed a).isUTerm
  have qb := (successorNumeral_closed b).isUTerm
  have qc := (successorNumeral_closed (a*b)).isUTerm
  have qd := (successorNumeral_closed (a*b+a)).isUTerm
  have hm : IsUTerm ℒₒᵣ (qqMul (successorNumeral a) (successorNumeral b)) := by
    simp [qqMul,qa,qb]
  have ha : IsUTerm ℒₒᵣ (qqAdd (successorNumeral (a*b)) (successorNumeral a)) := by
    simp [qqAdd,qc,qa]
  simpa [S,SNum,target,NativeLiteralAddProof.target,Semiformula.imp_def,←successorNumeral_succ,
    mul_add,neg_eq hm qc,neg_eq ha qd] using h0

private def por (p q : Program) : Program :=
  .plus (.pair (.constant 5) (.pair p q)) .one
private def pneg (p : Program) : Program := .call nativeNegProgram p

private def stepProg : Program :=
  let a := Program.par
  let b := Program.k
  let c := Program.times a b
  let d := Program.plus c a
  let m := tar a b
  let n := tar a (.plus b .one)
  let z := Program.call NativeLiteralAddProof.addTarget (.pair a c)
  let cert := stepCert a b c d
  let afterMajor := .call mpProofProgram (.pair m (.pair (por (pneg z) n) (.pair cert Program.acc)))
  let dAdd := .call NativeLiteralAddProof.addProof (.pair a c)
  .call mpProofProgram (.pair z (.pair n (.pair afterMajor dAdd)))

def mulProof : Program := .recN initial stepProg

theorem mulProof_primrec : Primrec (Native.run mulProof) := Native.run_primrec _

private theorem target_isFormula (a b : V) : IsFormula ℒₒᵣ (target a b) := by
  have a₁ := successorNumeral_closed a
  have b₁ := successorNumeral_closed b
  have c₁ := successorNumeral_closed (a*b)
  simp [target,qqEQ,qqMul,a₁,b₁,c₁]

private theorem addTarget_isFormula (a b : V) :
    IsFormula ℒₒᵣ (NativeLiteralAddProof.target a b) := by
  have a₁ := successorNumeral_closed a
  have b₁ := successorNumeral_closed b
  have c₁ := successorNumeral_closed (a+b)
  simp [NativeLiteralAddProof.target,qqEQ,qqAdd,a₁,b₁,c₁]

private theorem mulProof_zero (a : V) : mulProof.eval ⟪(0:V),a⟫ = initial.eval a := by
  simp only [mulProof,Program.eval_rec_zero]

private theorem mulProof_next (a b : V) :
    mulProof.eval ⟪b+1,a⟫ =
    let z := NativeLiteralAddProof.target (a*b) a
    let n := target a (b+1)
    let j := neg ℒₒᵣ z ^⋎ n
    let cert := (stepCert (.fst .arg) (.snd .arg) (.times (.fst .arg) (.snd .arg))
      (.plus (.times (.fst .arg) (.snd .arg)) (.fst .arg))).eval ⟪a,b⟫
    let d := mpProofProgram.eval ⟪target a b,j,cert,mulProof.eval ⟪b,a⟫⟫
    mpProofProgram.eval ⟪z,n,d,NativeLiteralAddProof.addProof.eval ⟪a,a*b⟫⟫ := by
  let C := (stepCert (.fst .arg) (.snd .arg) (.times (.fst .arg) (.snd .arg))
      (.plus (.times (.fst .arg) (.snd .arg)) (.fst .arg))).eval ⟪a,b⟫
  have hs (d : V) : (stepCert Program.par Program.k (.times Program.par Program.k)
      (.plus (.times Program.par Program.k) Program.par)).eval ⟪b,d,a⟫ = C := by
    simp [C,stepCert,adj,Program.k,Program.par]
  have hn : nativeNegProgram.eval (NativeLiteralAddProof.target (a*b) a) =
      neg ℒₒᵣ (NativeLiteralAddProof.target (a*b) a) :=
    nativeNegCode_exact (addTarget_isFormula (a*b) a).isUFormula
  simp only [mulProof,Program.eval_rec_succ,stepProg,Program.eval_call,Program.eval_pair,tar_exact,
    Program.eval_plus,Program.eval_times,Program.eval_one,Program.k,Program.acc,Program.par,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,
    NativeLiteralAddProof.addTarget_exact,por,pneg,Program.eval_constant,Nat.cast_ofNat,qqOr,hn]
  simp only [Program.k,Program.par] at hs
  rw [hs]

private theorem mulProof_native (a : V) : ∀ b : V,
    (𝗣𝗔 : ArithmeticTheory).Proof (mulProof.eval ⟪b,a⟫) (target a b) := by
  haveI : 𝚺₁-Function₁ (successorNumeral : V → V) := succNum_defined.to_definable
  haveI : FirstOrder.Language.DefinableFunction₁ ℒₒᵣ (successorNumeral : V → V) := fromSigma
  haveI : FirstOrder.Language.DefinableRel ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
  apply paInd
  · unfold target
    arith_def
  · rw [mulProof_zero]
    exact (proof_empty _ _).mp (initial_ok a)
  · intro b ih
    rw [mulProof_next]
    apply (proof_empty _ _).mp
    have hZ := addTarget_isFormula (a*b) a
    have hN := target_isFormula a (b+1)
    have hJ : IsFormula ℒₒᵣ (neg ℒₒᵣ (NativeLiteralAddProof.target (a*b) a) ^⋎ target a (b+1)) :=
      by simp [hZ,hN]
    have h₁ := mpProofProgram_checked (target_isFormula a b) hJ (cert_ok a b) ((proof_empty _ _).mpr ih)
    exact mpProofProgram_checked hZ hN h₁ (NativeLiteralAddProof.addProof_checked (a*b) a)

theorem mulProof_checked (a b : V) : Proof 0 (mulProof.eval ⟪b,a⟫) (target a b) :=
  (proof_empty _ _).mpr (mulProof_native a b)

def mulTarget : Program := tar (.snd .arg) (.fst .arg)

theorem mulTarget_exact (a b : V) : mulTarget.eval ⟪b,a⟫ = target a b := by
  simp only [mulTarget,tar_exact,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]

def mulVerification : Sentence ℒₒᵣ :=
  “∀ e, ∃ d f, !mulProof.graph d e ∧ !mulTarget.graph f e ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

theorem paVerifiesMulProof : (𝗣𝗔 : ArithmeticTheory) ⊢ mulVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have H (e : M) : (𝗣𝗔 : ArithmeticTheory).Proof (mulProof.eval e) (mulTarget.eval e) := by
    rw [←pair_unpair e,mulTarget_exact]
    exact mulProof_native (π₂ e) (π₁ e)
  simpa [mulVerification,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using H

#print axioms paVerifiesMulProof
#print axioms mulProof_primrec
#print axioms mulProof_checked
end
end PropSnd.NumeralRule.NativeLiteralMulProof

