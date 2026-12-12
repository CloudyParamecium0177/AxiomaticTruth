import PropSnd.NumeralRule.PositiveHistoryLobTailCert
import PropSnd.NumeralRule.PositiveHistoryNativeD1

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.NumeralRule.FinitePAProof PropSnd.NumeralRule.NativeLow
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

private def ptag (tag : Nat) (s args : Program) : Program :=
  .plus (.pair s (.pair (.constant tag) args)) .one

/-- Actual internal proof-code introduction of the inherited disjunct
in the next stage of ordinary PA necessitation. -/
def nativeD1StepP : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let w := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let atR := fun j => Program.call (Internal.atProgram vectorNamedProvability) (.pair j (.pair K w))
  let p := Program.call encodeFormulaP (atR i)
  let q := Program.call encodeFormulaP (atR (.plus i .one))
  let c := rightP q
  let s := Program.ins q .zero
  let f := ptag 6 (.ins p (.ins c s)) d
  ptag 3 s (.pair p (.pair c f))

theorem nativeD1StepP_primrec : Primrec (Native.run nativeD1StepP) :=
  Native.run_primrec _

open private body closedCritical from PropSnd.NumeralRule.Interpretation in
open private encode_or from PropSnd.NumeralRule.NativeFixedFormulaQuote in
set_option maxHeartbeats 1600000 in
theorem nativeD1StepP_checked {i K w d : V}
    (hd : Proof 0 d (encodeFormula (Internal.atCode vectorNamedProvability i K w))) :
    Proof 0 (nativeD1StepP.eval ⟪i,K,w,d⟫)
       (encodeFormula (Internal.atCode vectorNamedProvability (i+1) K w)) := by
  let b := vectorNamedProvability
  let p := Internal.atCode b i K w
  let t := Internal.atCode b (i+1) K w
  let c := exQ 1 (body b K w (variableTerm 1) (Internal.template b i K))
  have e : t = Code.or p c := by
    unfold t Internal.atCode
    rw [Internal.template_succ,sub_or,closedCritical]
    rfl
  let P := encodeFormula p
  let C := encodeFormula c
  let Q := qqOr P C
  have eq : encodeFormula t = Q := by rw [e,encode_or]
  have hP : IsFormula ℒₒᵣ P := (encode_signed p).1
  have hC : IsFormula ℒₒᵣ C := (encode_signed c).1
  have hQ : IsFormula ℒₒᵣ Q := by simp [Q,hP,hC]
  let s : V := {Q}
  let f := Bootstrapping.wkRule (insert P (insert C s)) d
  have hsub : ({P}:V) ⊆ insert P (insert C s) := by intro x hx; simp at hx; simp [hx]
  have hwf : IsFormulaSet ℒₒᵣ (insert P (insert C s)) := by simp [s,hP,hC,hQ]
  have hpd : (𝗣𝗔 : ArithmeticTheory).DerivationOf d ({P}:V) := (proof_empty _ _).mp hd
  have hD : (𝗣𝗔 : ArithmeticTheory).DerivationOf f (insert P (insert C s)) :=
    ⟨by simp [f],Theory.Derivation.wkRule hwf hsub hpd⟩
  have hmem : Q ∈ s := by simp [s]
  have hO : Proof 0 (Bootstrapping.orIntro s P C f) Q :=
    (proof_empty _ _).mpr ⟨by simp [s],Theory.Derivation.orIntro hmem hD⟩
  change Proof 0 (nativeD1StepP.eval ⟪i,K,w,d⟫) (encodeFormula t)
  rw [eq]
  have ep : Internal.atCode vectorNamedProvability i K w = p := rfl
  have et : Internal.atCode vectorNamedProvability (i+1) K w = t := rfl
  simpa [nativeD1StepP,ptag,encodeFormulaP_exact,ep,et,eq,f,s,Q,P,C,qqOr,
    Bootstrapping.wkRule,Bootstrapping.orIntro,singleton_eq_insert,emptyset_def] using hO

/-- Iterate the proof-code transformer from an actual checked stage-zero
seed. Input is ⟪rank,⟪K,w,seed⟫⟫. -/
def nativeD1FoldP : Program :=
  .recN (.snd (.snd .arg))
    (.call nativeD1StepP (.pair Program.k
      (.pair (.fst Program.par) (.pair (.fst (.snd Program.par)) Program.acc))))

theorem nativeD1FoldP_primrec : Primrec (Native.run nativeD1FoldP) :=
  Native.run_primrec _

open private nativeAtDefinable from PropSnd.NumeralRule.PositiveHistoryNativeD1 in
set_option maxHeartbeats 1800000 in
theorem nativeD1FoldP_checked (i K w d : V)
    (hd : Proof 0 d (encodeFormula (Internal.atCode vectorNamedProvability 0 K w))) :
    Proof 0 (nativeD1FoldP.eval ⟪i,⟪K,w,d⟫⟫)
       (encodeFormula (Internal.atCode vectorNamedProvability i K w)) := by
  simp only [proof_empty] at hd ⊢
  induction i using paInd
  · letI : 𝚺₁-Function₃ (Internal.atCode vectorNamedProvability : V → V → V → V) := nativeAtDefinable
    letI : Language.DefinableFunction₃ ℒₒᵣ
        (Internal.atCode vectorNamedProvability : V → V → V → V) := fromSigma
    letI : Language.DefinableFunction₁ ℒₒᵣ (encodeFormula : V → V) := fromSigma
    letI : Language.DefinableFunction₁ ℒₒᵣ (nativeD1FoldP.eval : V → V) :=
      progDef nativeD1FoldP
    arith_def
  case z => simpa [nativeD1FoldP] using hd
  case step i ih =>
    have r := nativeD1StepP_checked ((proof_empty _ _).mpr ih)
    rw [proof_empty] at r
    simpa [nativeD1FoldP, Program.eval_rec_succ, Program.k, Program.par, Program.acc] using r

/-- Code graph used to specify the exact native rank target of the fold. -/
def nativeD1CodeP (zero : Bool) : Program :=
  .call encodeFormulaP (.call (Internal.atProgram vectorNamedProvability)
    (.pair (if zero then .zero else .fst .arg)
      (.pair (.fst (.snd .arg)) (.fst (.snd (.snd .arg))))))

theorem nativeD1CodeP_exact (zero : Bool) (i K w d : V) :
    (nativeD1CodeP zero).eval ⟪i,⟪K,w,d⟫⟫ =
      encodeFormula (Internal.atCode vectorNamedProvability (if zero then 0 else i) K w) := by
  cases zero <;> simp [nativeD1CodeP,encodeFormulaP_exact]

/-- Arithmetic certification of the all-rank fold as an actual PA theorem.
It does not synthesize the initial checked rank-zero certificate. -/
def verifiesNativeD1Fold : Sentence ℒₒᵣ :=
  “∀ i k w d z₁ z₂ z₃ f₀,
    !pairDef z₁ w d ∧ !pairDef z₂ k z₁ ∧ !pairDef z₃ i z₂ ∧
    !((nativeD1CodeP true).graph) f₀ z₃ ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f₀ →
    ∃ out f, !(nativeD1FoldP.graph) out z₃ ∧ !((nativeD1CodeP false).graph) f z₃ ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma out f”

set_option maxHeartbeats 2500000 in
theorem paVerifiesNativeD1Fold : (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesNativeD1Fold := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verifiesNativeD1Fold, models_iff, (Program.impl _).spec.iff, ← proof_empty]
  intro i k w d z₁ z₂ z₃ f₀ h₁ h₂ h₃ hf hd
  subst z₁ z₂ z₃ f₀
  change Proof 0 (nativeD1FoldP.eval _) ((nativeD1CodeP false).eval _)
  change Proof 0 d ((nativeD1CodeP true).eval _) at hd
  rw [nativeD1CodeP_exact] at hd ⊢
  exact nativeD1FoldP_checked i k w d hd

end
end PropSnd.NumeralRule.PositiveHistory
