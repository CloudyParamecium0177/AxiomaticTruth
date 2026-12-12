import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeDeductiveShape
import PropSnd.NumeralRule.NativeDeductionTerminalSeed
namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness WitnessVectorBase PositiveHistory NativeFixedNormalize
open private eval_terminal eval_range from PropSnd.NumeralRule.Interpretation
open private graph_eval from PropSnd.NumeralRule.NativeLiteralConcatProof
open private forward_semantic reverse_semantic from PropSnd.NumeralRule.NativeDeductionTerminalSeed

private abbrev CG := NativeLiteralConcatProof.graph

/-- K,v,J,w,u,m,n,y,x. The backward map of ranges has *sentence*
preimages, which is essential for using the guarded induction hypothesis. -/
def packCore : Semisentence ℒₒᵣ 3 :=
  ∀' ∀' “!SG #1 → !IG #0 #3 #1 →
    ((∀' (!NT #3 #2 #0 → ∃' (!NT #6 #2 #0 ∧
      ∀' (!RG #1 #0 → ∃' (!RG #3 #0 ∧ (!SG #0 ∧ !IG #1 #7 #0)))))) ∧
      (∀' (!NT #5 #1 #0 → !NT #3 #2 #0)))”

def packMatrix : Semisentence ℒₒᵣ 3 := (CG ⇜ ![#0,#2,#1]) ➝ (SG ⇜ ![#1]) ➝ packCore
def packSeed : Sentence ℒₒᵣ := ∀' ∀' ∀' packMatrix

private theorem readCG (v : Fin 3 → V) :
    Semiformula.Evalbm V v CG ↔ v 0 = concat (v 1) (v 2) := by
  have e : v = ![v 0,v 1,v 2] := by funext j; fin_cases j <;> rfl
  exact (congrArg (fun a => Semiformula.Evalbm V a CG) e).to_iff.trans (graph_eval _ _ _)

private theorem readIG (v : Fin 3 → V) :
    Semiformula.Evalbm V v IG ↔ v 0 = Code.imp (v 1) (v 2) :=
  (normalFormula_eval _ _).trans (vectorImpGraph_read _)

private theorem readSG (v : Fin 1 → V) :
    Semiformula.Evalbm V v SG ↔ Sent (v 0) := by
  rw [normalFormula_eval]; simp

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem readNT (v : Fin 3 → V) :
    Semiformula.Evalbm V v NT ↔ Semiformula.Evalbm V ![v 0,v 1,v 2] NT := by
  have e : v = ![v 0,v 1,v 2] := by funext j; fin_cases j <;> rfl
  exact (congrArg (fun a => Semiformula.Evalbm V a NT) e).to_iff

private def TM (K w m : V) := Semiformula.Evalbm V ![K,w,m] NT
omit [V ⊧ₘ* 𝗣𝗔] in
private theorem readTM (v : Fin 3 → V) : Semiformula.Evalbm V v NT ↔ TM (v 0) (v 1) (v 2) := readNT v

private theorem readRG (v : Fin 2 → V) :
    Semiformula.Evalbm V v RG ↔ ∃ a, v 1 = replace 0 (num a) (v 0) := by
  have e : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  exact (congrArg (fun w => Semiformula.Evalbm V w RG) e).to_iff.trans
    ((normalFormula_eval _ _).trans (eval_range _ _))

theorem pa_packSeed : (𝗣𝗔 : ArithmeticTheory) ⊢ packSeed := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] packSeed
  simp [packSeed,packMatrix,packCore,readTM,readCG,readIG,readSG,readRG]
  intro K v hv w hw
  refine ⟨?_,fun m h => reverse_semantic K v w m hw h⟩
  intro m h
  refine ⟨Code.imp v m,forward_semantic K v w m hv h,?_⟩
  have hm := ((eval_terminal _ _ _ _).mp ((normalFormula_eval _ _).mp h)).2.1
  intro a
  refine ⟨replace 0 (num a) m,⟨a,rfl⟩,sentInstance hm a,?_⟩
  rw [sub_imp,hv]
end
end PropSnd.NumeralRule.NativeDeductive

