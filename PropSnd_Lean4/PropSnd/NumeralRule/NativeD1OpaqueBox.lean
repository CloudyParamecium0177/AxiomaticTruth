import PropSnd.NumeralRule.NativeD1OpaqueWire
import PropSnd.NumeralRule.NativeD1GuardDischarge

/-! Discharge the actual oldDiagonalGraph guard of NativeOpaqueD1Family
with its generated PA proof. No guard input, list certificate, rank bound
or assumed proof of the target is supplied to the resulting program. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (Circuit seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold

open NamedEncode PropSnd.Arithmetic.Code PropSnd.Witness WitnessVectorBase
open NativeLobOpaqueDiagonal

attribute [local irreducible] oldW oldDiagonalGraph oldDiagonal
theorem old_transport (base : Semisentence ℒₒᵣ 2) :
    Transports (oldW base) (oldDiagonalGraph base) := by
  intro M _ _ i K
  exact (oldDiagonalGraph_models base ((oldW base).value.eval ⟪i,K⟫) i K).mpr (oldW_exact base i K)

def oldGuardP (base : Semisentence ℒₒᵣ 2) : Program :=
  convertP (oldW base) (oldDiagonalGraph base) (old_transport base)

theorem oldGuardP_checked (base : Semisentence ℒₒᵣ 2) (i K : V) :
    Proof 0 ((oldGuardP base).eval ⟪i,K⟫)
      (encodeFormula (NativeGroundBoxSeed.guard (oldDiagonalGraph base) (oldDiagonal base i K) i K)) := by
  have h := convertP_checked (oldW base) (oldDiagonalGraph base) (old_transport base) i K
  rw [oldW_exact] at h
  exact h

def oldBoxState (base : Semisentence ℒₒᵣ 2) : Program :=
  removeGuard (boxGuardState base) (oldGuardP base)
def oldBoxP (base : Semisentence ℒₒᵣ 2) : Program := .fst (oldBoxState base)
def oldBoxTarget (base : Semisentence ℒₒᵣ 2) : Program := .snd (oldBoxState base)

theorem oldBoxP_primrec (base : Semisentence ℒₒᵣ 2) : Primrec (Native.run (oldBoxP base)) :=
  Native.run_primrec _

attribute [local irreducible] boxGuardState oldGuardP

theorem oldBoxP_checked (base : Semisentence ℒₒᵣ 2) (i K J : V) :
    let target := encodeFormula (Internal.atCode vectorNamedProvability 0 J (oldDiagonal base i K))
    Proof 0 ((oldBoxP base).eval ⟪i,K,J⟫) target ∧ (oldBoxTarget base).eval ⟪i,K,J⟫ = target := by
  have hs := boxGuardProof_literal base i K J
  dsimp only [boxGuardProof,boxGuardTarget] at hs
  rw [Program.eval_fst,Program.eval_snd,←proof_empty] at hs
  dsimp only [oldBoxP,oldBoxTarget]
  rw [Program.eval_fst,Program.eval_snd]
  exact removeGuard_checked _ _ i K J _ _ hs (oldGuardP_checked base i K)

def verifiesOutputs (p f : Program) : Sentence ℒₒᵣ :=
  “∀ x, ∃ d y, !(p.graph) d x ∧ !(f.graph) y x ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d y”

theorem pa_outputs (p f : Program) (h : ∀ {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (x : M),
    Proof 0 (p.eval x) (f.eval x)) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs p f := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have k (x : M) : (𝗣𝗔 : ArithmeticTheory).Proof (p.eval x) (f.eval x) := (proof_empty _ _).mp (h x)
  simpa [verifiesOutputs,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using k

attribute [local irreducible] oldBoxP oldBoxTarget

theorem paVerifiesOldBox (base : Semisentence ℒₒᵣ 2) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs (oldBoxP base) (oldBoxTarget base) := by
  apply pa_outputs
  intro M _ _ x
  have e : x = ⟪π₁ x,π₁ (π₂ x),π₂ (π₂ x)⟫ := by simp
  have h := oldBoxP_checked base (π₁ x) (π₁ (π₂ x)) (π₂ (π₂ x))
  rw [e,h.2]
  exact h.1

end
end PropSnd.NumeralRule.NativeD1Wire
