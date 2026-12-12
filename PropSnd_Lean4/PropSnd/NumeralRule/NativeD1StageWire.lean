import PropSnd.NumeralRule.NativeD1IterateProof
import PropSnd.NumeralRule.NativeStagePairCircuits

/-! Literal old syntactic stage generation. This wire simultaneously computes
the open template and its closed instance, and generates a PA derivation of
the corresponding paired arithmetic graph instance. -/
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

open NativeStagePair PropSnd.Witness PropSnd.Arithmetic.Code

def stageInit (base : Semisentence ℒₒᵣ 2) : Wire :=
  comp (get true false) (get true true) (circuit (zeroCircuit base))

def stageStep (base : Semisentence ℒₒᵣ 2) : Wire :=
  let K := get true false
  let w := get true true
  let B := get false false
  let C := get false true
  let H := comp B B (circuit inheritedCircuit)
  let a₀ := comp K w (circuit (terminalOpenCircuit base))
  let a₁ := comp K w (circuit (terminalClosedCircuit base))
  let y₀ := comp a₀ H (circuit branchCircuit)
  let y₁ := comp a₁ H (circuit branchCircuit)
  comp (comp B y₀ (circuit mergeCircuit)) (comp C y₁ (circuit mergeCircuit)) (circuit pairCircuit)

def stageWire (base : Semisentence ℒₒᵣ 2) : Wire := iterate (stageInit base) (stageStep base)

theorem circuit_val (c : Circuit) : (circuit c).value = c.program := rfl

theorem get_val (second right : Bool) (a b : V) :
    (get second right).value.eval ⟪a,b⟫ =
      let u := if second then b else a
      if right then π₂ u else π₁ u := by
  cases second <;> cases right <;> simp [get,fieldP,inputP]

theorem pair_val (a b : V) : pairCircuit.program.eval ⟪a,b⟫ = ⟪a,b⟫ := by
  simp [pairCircuit,Circuit.program]

open private seed from PropSnd.NumeralRule.NativeStagePairProgram in
theorem stageInit_exact (base : Semisentence ℒₒᵣ 2) (K w : V) :
    (stageInit base).value.eval ⟪0,K,w⟫ = (stagePairP base).eval ⟪0,K,w⟫ := by
  simp only [stageInit,comp_eval,circuit_val,get_val,Bool.false_eq_true,if_false,if_true,
    pi₁_pair,pi₂_pair,zeroCircuit_program,stagePairP,Program.eval_rec_zero]

theorem stageStep_exact (base : Semisentence ℒₒᵣ 2) (b c K w : V) :
    (stageStep base).value.eval ⟪⟪b,c⟫,⟪K,w⟫⟫ =
      ⟪Code.or b (Internal.critical base K b), Code.or c (closedTail base K w b)⟫ := by
  simp only [stageStep,comp_eval,circuit_val,get_val,Bool.false_eq_true,if_false,if_true,
    pi₁_pair,pi₂_pair,pair_val,terminalOpen_exact,terminalClosed_exact,inherited_exact,
    branch_exact,merge_exact,Internal.critical,closedTail]

theorem stageWire_exact (base : Semisentence ℒₒᵣ 2) (i K w : V) :
    (stageWire base).value.eval ⟪i,K,w⟫ =
      ⟪Internal.template base i K, Internal.atCode base i K w⟫ := by
  have H : ∀ j : V, (stageWire base).value.eval ⟪j,K,w⟫ =
      (stagePairP base).eval ⟪j,K,w⟫ := by
    apply paInd
    · arith_def
    · rw [stageWire,iterate_zero,stageInit_exact]
    · intro j ih
      rw [stageWire,iterate_succ,←show stageWire base = iterate (stageInit base) (stageStep base) from rfl,
        ih,stagePair_exact,stageStep_exact,stagePair_exact,Internal.template_succ,literal_at_succ]
  exact (H i).trans (stagePair_exact base i K w)

theorem stageWire_proof (base : Semisentence ℒₒᵣ 2) (i K w : V) :
    Proof 0 ((stageWire base).certificate.eval ⟪i,K,w⟫)
      (at3 (stageWire base).relation
        ⟪Internal.template base i K, Internal.atCode base i K w⟫ i ⟪K,w⟫).val := by
  rw [←stageWire_exact]
  exact (stageWire base).checked i _

end
end PropSnd.NumeralRule.NativeD1Wire
