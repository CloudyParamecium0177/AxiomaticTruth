import PropSnd.NumeralRule.PositiveHistoryD2Arithmetic
import PropSnd.NumeralRule.NativeLiteralVectorImpTarget

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeProofNumeralSpecialize NativeLiteralVectorImp PositiveHistory PropSnd.Definability
open NativeFixedNormalize (normalFormula normalFormula_eval)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

private abbrev Tag := NativeLiteralMulAddGraph.graph
private abbrev Pair := NativeLiteralPairProof.graph
private abbrev AGraph := normalFormula vectorAndGraph

def jointCoefficient : Semisentence ℒₒᵣ 4 :=
  “z d q p. !Pair d p q → !Tag z d !!(tagNumeral 4) !!(tagNumeral 2) → !AGraph z p q”

open private graph_eval from PropSnd.NumeralRule.NativeLiteralPairProof
open private lit_eval from PropSnd.NumeralRule.NativeLiteralVectorImpArithmetic

theorem paJointCoefficient : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' jointCoefficient := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' jointCoefficient)
  simp [jointCoefficient,normalFormula_eval]
  intro p q d z hd hz
  let v : Fin 4 → M := ![z,d,q,p]
  have h₁ : (fun j => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 4),#3,#2] j)) = ![d,p,q] := by
    funext j; fin_cases j <;> rfl
  have h₂ : (fun j => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 4),#1,tagNumeral 4,tagNumeral 2] j)) = ![z,d,(4:M),2] := by
    funext j; fin_cases j <;> simp [v,lit_eval]
  have h₃ : (fun j => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 4),#3,#2] j)) = ![z,p,q] := by
    funext j; fin_cases j <;> rfl
  rw [h₁,graph_eval] at hd
  rw [h₂,NativeLiteralMulAddGraph.graph_read] at hz
  rw [h₃,vectorAndGraph_read]
  change d = ⟪p,q⟫ at hd
  change z = d*4+2 at hz
  change z = Code.and p q
  rw [hz,hd]
  rfl

def jointLiteralTarget (p q : V) : F V 0 :=
  (⌜AGraph⌝ : F V 3).subst ![SNum (Code.and p q),SNum p,SNum q]

open private tagNumeral_inst subst_quote_closed from PropSnd.NumeralRule.NativeLiteralVectorImpTarget
attribute [local irreducible] jointCoefficient

theorem jointCoeff_exact (p q : V) :
    let d := ⟪p,q⟫
    let z := Code.and p q
    ((⌜jointCoefficient⌝ : F V 4).subst ![SNum z,SNum d,SNum q,SNum p]) =
      (NativeLiteralPairProof.targetF p q ➝ NativeLiteralMulAddGraph.targetF d 4 2 ➝
        jointLiteralTarget p q) := by
  intro d z
  let x : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![SNum z,SNum d,SNum q,SNum p]
  have pair1 := subst_quote_closed Pair
    (![ #1,#3,#2] : Fin 3 → ClosedSemiterm ℒₒᵣ 4)
    x ![SNum d,SNum p,SNum q] (by intro j; fin_cases j <;> simp [x])
  have tag2 := subst_quote_closed Tag
    (![ #0,#1,tagNumeral 4,tagNumeral 2] : Fin 4 → ClosedSemiterm ℒₒᵣ 4)
    x ![SNum z,SNum d,SNum (4:V),SNum (2:V)] (by
      intro j
      fin_cases j
      · simp [x]
      · simp [x]
      · exact tagNumeral_inst 4 x
      · exact tagNumeral_inst 2 x)
  have done := subst_quote_closed AGraph
    (![ #0,#3,#2] : Fin 3 → ClosedSemiterm ℒₒᵣ 4)
    x ![SNum z,SNum p,SNum q] (by intro j; fin_cases j <;> simp [x])
  change (⌜jointCoefficient⌝ : F V 4).subst x = _
  simp only [jointCoefficient,LCWQIsoGödelQuote.imply,Bootstrapping.Semiformula.substs_imp]
  rw [pair1,tag2,done]
  rfl

end
end PropSnd.NumeralRule.NativeJointTerminal

