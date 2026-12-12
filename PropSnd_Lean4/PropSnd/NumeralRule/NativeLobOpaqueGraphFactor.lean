import PropSnd.NumeralRule.NativeLobOpaqueDiagonal
import PropSnd.NumeralRule.NativeFixedNormalize

/-! Split arithmetic verification of the opaque diagonal assembler:
short straight-line syntax operation on already-built numeral codes,
and exactly two old numeral graphs. The first numeral argument is
fixed externally in the diagonal invocation; the rank body stays opaque. -/
namespace PropSnd.NumeralRule.NativeLobOpaqueDiagonal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness Code NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def opaqueCoreP : Program :=
  let g := Program.fst .arg
  let b := Program.fst (.snd .arg)
  let ng := Program.fst (.snd (.snd .arg))
  let nb := Program.snd (.snd (.snd .arg))
  let gEq := Program.eqn (.varTerm .one) ng
  let bEq := Program.eqn (.varTerm (.constant 2)) nb
  let G := Program.exQ .one (.conj gEq (.exQ (.constant 2) (.conj bEq g)))
  .allQ .zero (.imp G (.neg b))

theorem opaqueCoreP_exact (g b ng nb : V) :
    opaqueCoreP.eval ⟪g,b,ng,nb⟫ =
      allQ 0 (imp (exQ 1 (Code.and (eqn (variableTerm 1) ng)
        (exQ 2 (Code.and (eqn (variableTerm 2) nb) g)))) (Code.neg b)) := by
  simp [opaqueCoreP]

def oldNumeralP : Program := .num .arg

theorem oldNumeralP_exact (x : V) : oldNumeralP.eval x = num x := by
  simp [oldNumeralP]

theorem opaqueWrap_factor (g b : V) :
    opaqueWrap g b = opaqueCoreP.eval ⟪g,b,num g,num b⟫ := by
  rw [opaqueCoreP_exact,opaqueWrap,opaqueGuard]

def literalFactorGraph : Semisentence ℒₒᵣ 3 :=
  “y g b. ∃ ng nb v w z, !pairDef v ng nb ∧ !pairDef w b v ∧ !pairDef z g w ∧
     !oldNumeralP.graph ng g ∧ !oldNumeralP.graph nb b ∧ !opaqueCoreP.graph y z”

set_option maxHeartbeats 700000 in
theorem literalFactorGraph_exact (y g b : V) :
    Semiformula.Evalbm V ![y,g,b] literalFactorGraph ↔ y = opaqueWrap g b := by
  simp [literalFactorGraph,(Program.impl _).spec.iff,oldNumeralP_exact,opaqueWrap_factor g b]

attribute [local irreducible] opaqueGraph literalFactorGraph
private theorem env_id {M : Type} [ORingStructure M] (a b c : M) :
    (fun i => FirstOrder.Semiterm.val (standardModel M) ![a,b,c] Empty.elim
      (![ #0, #1, #2 ] i)) = ![a,b,c] := by
  funext i
  fin_cases i <;> simp

set_option maxHeartbeats 800000 in
theorem PA_factor_opaque_graph : (𝗣𝗔 : ArithmeticTheory) ⊢
    “∀ b g y, !opaqueGraph y g b ↔ !literalFactorGraph y g b” := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff]
  intro b g y
  rw [env_id]
  exact (opaqueGraph_exact y g b).trans (literalFactorGraph_exact y g b).symm

theorem PA_opaque_functional : (𝗣𝗔 : ArithmeticTheory) ⊢
    “∀ b g d, !(normalFormula opaqueGraph) d g b →
      ∀ y, !(normalFormula opaqueGraph) y g b ↔ d = y” := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,normalFormula_eval]
  intro b g d h y
  rw [env_id] at h
  have hv : (fun i => FirstOrder.Semiterm.val (standardModel M) ![y,d,g,b]
      Empty.elim (![ #0, #2, #3 ] i)) = ![y,g,b] := by
    funext i
    fin_cases i <;> simp
  rw [hv]
  exact (opaqueGraph_exact y g b).trans (by
    have hEq := (opaqueGraph_exact d g b).mp h
    rw [hEq]
    exact eq_comm)

end
end PropSnd.NumeralRule.NativeLobOpaqueDiagonal
