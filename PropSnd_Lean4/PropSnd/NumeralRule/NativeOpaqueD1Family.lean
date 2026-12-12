import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeGroundBoxSeed
import PropSnd.NumeralRule.NativeLobOpaqueDiagonalPR
import PropSnd.NumeralRule.NativeStagePairProgram
import PropSnd.NumeralRule.FinitePAMonotone
import PropSnd.NumeralRule.WitnessVectorBase

/-! Derive a fixed PA coefficient for the *specific* opaque diagonal family.
The arithmetic graph concerns the old sentence (L_{new}↔¬P_i(L_{new})),
not a coded proof. Its exact old instance is used to build P₀ in the same
stage language. -/
namespace PropSnd.NumeralRule.NativeLobOpaqueDiagonal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness
open NativeFixedNormalize FinitePAProof NamedEncode NativeStagePair WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 950000

def oldDiagonalP (base : Semisentence ℒₒᵣ 2) : Program :=
  let L := opaqueDiagP base
  let c := .snd (.call (stagePairP base) (.pair (.fst .arg) (.pair (.snd .arg) L)))
  .iffCode L (.neg c)

def oldDiagonal (base : Semisentence ℒₒᵣ 2) (i K : V) : V :=
  let L := opaqueDiag base i K
  Code.iffCode L (Code.neg (Internal.atCode base i K L))

theorem oldDiagonalP_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (oldDiagonalP base).eval ⟪i,K⟫ = oldDiagonal base i K := by
  unfold oldDiagonalP oldDiagonal
  simp only [interp_iff,Program.eval_snd,Program.eval_call,Program.eval_pair,
    Program.eval_fst,Program.eval_arg,pi₁_pair,pi₂_pair,Code.interp_neg,
    opaqueDiagP_exact,stagePair_exact]

theorem oldDiagonal_sent (base : Semisentence ℒₒᵣ 2) (i K : V) :
    Sent (oldDiagonal base i K) := by
  have h := opaqueDiag_sent base i K
  have j := sentNeg _ (Internal.sent_atCode base i K (opaqueDiag base i K))
  exact sentAnd _ _ (sentImp _ _ h j) (sentImp _ _ j h)

theorem oldDiagonal_in_extension (base : Semisentence ℒₒᵣ 2) (i K J : V) :
    FinitePAProof.Provable J (encodeFormula (oldDiagonal base i K)) := by
  refine ⟨(diagonalProofP base).eval ⟪i,K⟫,?_⟩
  apply native_PA_proof_in_extension
  have H := diagonalProofP_checked base i K
  rw [diagonalTargetP_exact] at H
  exact H

theorem oldDiagonal_stage_zero_named (base : Semisentence ℒₒᵣ 2) (i K J : V) :
    Semiformula.Evalbm V ![J,oldDiagonal base i K] (stage namedProvability 0) := by
  apply (eval_stage namedProvability 0 J (oldDiagonal base i K)).mpr
  refine ⟨oldDiagonal_sent base i K,?_⟩
  apply (namedProvability_exact ![J,oldDiagonal base i K]).mpr
  exact oldDiagonal_in_extension base i K _

theorem oldDiagonal_stage_zero_vector (base : Semisentence ℒₒᵣ 2) (i K J : V) :
    Semiformula.Evalbm V ![J,oldDiagonal base i K] (stage vectorNamedProvability 0) := by
  apply (eval_stage vectorNamedProvability 0 J (oldDiagonal base i K)).mpr
  refine ⟨oldDiagonal_sent base i K,?_⟩
  exact (vectorNamedProvability_exact ![J,oldDiagonal base i K]).mpr (oldDiagonal_in_extension base i K _)

/-- Literal arithmetic graph of the *old* sentence, foregoing any witness for
the PA checker proof of the sentence. -/
def oldDiagonalGraph (base : Semisentence ℒₒᵣ 2) : Semisentence ℒₒᵣ 3 :=
  “f i K. ∃ u, !pairDef u i K ∧ !((oldDiagonalP base).graph) f u”

theorem oldDiagonalGraph_models (base : Semisentence ℒₒᵣ 2) (f i K : V) :
    Semiformula.Evalbm V ![f,i,K] (oldDiagonalGraph base) ↔ f = oldDiagonal base i K := by
  simp [oldDiagonalGraph,(Program.impl (oldDiagonalP base) (V:=V)).spec.iff,oldDiagonalP_exact]

def vectorSeedBody (base : Semisentence ℒₒᵣ 2) : Semisentence ℒₒᵣ 4 :=
  NativeGroundBoxSeed.body (oldDiagonalGraph base)

def vectorSeedCoefficient (base : Semisentence ℒₒᵣ 2) : Sentence ℒₒᵣ :=
  ∀' ∀' ∀' ∀' vectorSeedBody base

theorem pa_vectorSeedCoefficient (base : Semisentence ℒₒᵣ 2) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ vectorSeedCoefficient base := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (vectorSeedCoefficient base)
  simp [vectorSeedCoefficient, vectorSeedBody, NativeGroundBoxSeed.body]
  intro J K i f h
  have e₀ : (fun q => FirstOrder.Semiterm.val (standardModel M) ![f,i,K,J] Empty.elim
      (![ #0,#1,#2 ] q)) = ![f,i,K] := by
    funext q; fin_cases q <;> simp
  have e₁ : (fun q => FirstOrder.Semiterm.val (standardModel M) ![f,i,K,J] Empty.elim
      (![ #3,#0 ] q)) = ![J,f] := by
    funext q; fin_cases q <;> simp
  rw [e₀,normalFormula_eval,oldDiagonalGraph_models] at h
  rw [e₁,h,normalFormula_eval]
  exact oldDiagonal_stage_zero_vector base i K J

/-- This output is a checked proof of the guarded D1 instance, not an
unguarded proof of the box: the arithmetic guard has to be discharged. -/
def boxGuardState (base : Semisentence ℒₒᵣ 2) : Program :=
  NativeGroundBoxSeed.seedState (oldDiagonalGraph base) (pa_vectorSeedCoefficient base) (oldDiagonalP base)

def boxGuardProof (base : Semisentence ℒₒᵣ 2) : Program := .fst (boxGuardState base)
def boxGuardTarget (base : Semisentence ℒₒᵣ 2) : Program := .snd (boxGuardState base)

theorem boxGuardProof_primrec (base : Semisentence ℒₒᵣ 2) : Primrec (Native.run (boxGuardProof base)) :=
  Native.run_primrec _

theorem boxGuardProof_literal (base : Semisentence ℒₒᵣ 2) (i K J : V) :
    let f := oldDiagonal base i K
    let target := encodeFormula (imp (NativeGroundBoxSeed.guard (oldDiagonalGraph base) f i K)
      (Internal.atCode vectorNamedProvability 0 J f))
    (𝗣𝗔 : ArithmeticTheory).Proof ((boxGuardProof base).eval ⟪i,K,J⟫) target ∧
      (boxGuardTarget base).eval ⟪i,K,J⟫ = target := by
  have H := NativeGroundBoxSeed.seedState_checked (oldDiagonalGraph base) (pa_vectorSeedCoefficient base)
    (oldDiagonalP base) i K J
  dsimp only at H ⊢
  rw [oldDiagonalP_exact] at H
  exact ⟨(proof_empty _ _).mp H.1,H.2⟩

def boxGuardVerification (base : Semisentence ℒₒᵣ 2) : Sentence ℒₒᵣ :=
  “∀ x, ∃ d f, !((boxGuardProof base).graph) d x ∧ !((boxGuardTarget base).graph) f x ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] boxGuardProof boxGuardTarget
theorem pa_boxGuardVerification (base : Semisentence ℒₒᵣ 2) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ boxGuardVerification base := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have h (x : M) :
      (𝗣𝗔 : ArithmeticTheory).Proof ((boxGuardProof base).eval x) ((boxGuardTarget base).eval x) := by
    have E : x = ⟪π₁ x,π₁ (π₂ x),π₂ (π₂ x)⟫ := by simp
    conv => lhs; rw [E]
    conv => rhs; rw [E]
    have H := boxGuardProof_literal base (π₁ x) (π₁ (π₂ x)) (π₂ (π₂ x))
    rw [H.2]
    exact H.1
  simpa [boxGuardVerification,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using h

end
end PropSnd.NumeralRule.NativeLobOpaqueDiagonal
