import PropSnd.NumeralRule.NativeD3Tree
import PropSnd.NumeralRule.NativeDeductivePackShape
import PropSnd.NumeralRule.PositiveHistoryD3NativeInduction

/-! One fixed PA coefficient combining the inherited and fresh transfers.
The two witnesses are built arithmetically, including the relation between
the ranges used in the fresh case. -/
namespace PropSnd.NumeralRule.NativeD3PR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeDeductive
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open PropSnd.Arithmetic.Code PropSnd.Witness WitnessVectorBase PositiveHistory NativeFixedNormalize
open private readTM readIG readSG readRG TM from PropSnd.NumeralRule.NativeDeductiveSeed
open private eval_terminal eval_range from PropSnd.NumeralRule.Interpretation
open private vector_positive_fresh_terminal from PropSnd.NumeralRule.PositiveHistoryPositiveSuccessor
open private d3GroundTransfer_model from PropSnd.NumeralRule.PositiveHistoryD3GroundTransfer

abbrev AG := normalFormula d3AtGraph
abbrev VG := normalFormula vectorNamedProvability
def HC : Semisentence ℒₒᵣ 3 := “K p q. ∃ a, !IG a p q ∧ !SG q ∧ !VG K a”

def transferMatrix : Semisentence ℒₒᵣ 2 :=
  ∀' ∀' “!AG #0 (#3 + 1) #2 #1 →
    ((∃' (!AG #0 #4 #3 #2 ∧ !HC #3 #0 #1)) ∧
      (∀' (!NT #3 #2 #0 → ∃' (!NT #4 #2 #0 ∧ ∀' (!RG #1 #0 →
        ∃' ∃' (!RG #4 #1 ∧ (!AG #0 #8 #7 #1 ∧ !HC #7 #0 #2)))))))”

private theorem readAG (v : Fin 4 → V) :
    Semiformula.Evalbm V v AG ↔ v 0 = Internal.atCode vectorNamedProvability (v 1) (v 2) (v 3) :=
  (normalFormula_eval _ _).trans (d3AtGraph_read _)

private theorem readVG (v : Fin 2 → V) :
    Semiformula.Evalbm V v VG ↔ VBase (v 0) (v 1) :=
  (normalFormula_eval _ _).trans
    ((vectorNamedProvability_exact _).trans (vector_base_iff (v 0) (v 1)).symm)

private theorem readHC (v : Fin 3 → V) :
    Semiformula.Evalbm V v HC ↔ Sent (v 2) ∧ VBase (v 0) (Code.imp (v 1) (v 2)) := by
  simp [HC,readIG,readSG,readVG]

attribute [local irreducible] vectorNamedProvability HC

set_option maxHeartbeats 2500000 in
theorem pa_transfer : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' transferMatrix := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' transferMatrix)
  simp [transferMatrix,readAG,readHC,readTM,readRG]
  intro i K p
  refine ⟨⟨Internal.sent_atCode vectorNamedProvability (i+1) K p,
    vector_positive_inherited_terminal i K p⟩,?_⟩
  intro m h
  let n := rejectReabstract (positiveInstanceMatrix m (Internal.template vectorNamedProvability i K))
  refine ⟨n,?_,?_⟩
  · apply (normalFormula_eval _ _).mpr
    rw [eval_terminal]
    exact ⟨Internal.sent_atCode vectorNamedProvability (i+1) K p,
      positiveInstanceMatrix_wrapped (Internal.only_template vectorNamedProvability K i) m,
      vector_positive_fresh_terminal i K p m ((normalFormula_eval _ _).mp h)⟩
  · intro x
    exact ⟨replace 0 (num x) m,⟨x,rfl⟩,d3GroundTransfer_model i K m x⟩

end
end PropSnd.NumeralRule.NativeD3PR
