import PropSnd.NumeralRule.FinitePAProof
import PropSnd.Arithmetic.Induction
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Iteration

/-! Actual Foundation code for a conjunction of the entire internal
finite list of premises; no standard-length assumption. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance paDeltaConjunction : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def conjunctionBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y K. !qqVerumDef y”
  succ := .mkSigma “y ih j K. ∃ q, !znthDef q K j ∧ !qqAndDef y q ih”

def conjunctionConstruction : PR.Construction V conjunctionBlueprint where
  zero _ := ^⊤
  succ v j ih := znth (v 0) j ^⋏ ih
  zero_defined := .mk fun v => by simp [conjunctionBlueprint]
  succ_defined := .mk fun v => by simp [conjunctionBlueprint]

def conjunction (K i : V) : V := conjunctionConstruction.result ![K] i

@[simp] theorem conjunction_zero (K : V) : conjunction K 0 = ^⊤ := by
  simp [conjunction,conjunctionConstruction]

@[simp] theorem conjunction_succ (K i : V) :
    conjunction K (i+1) = znth K i ^⋏ conjunction K i := by
  simp [conjunction,conjunctionConstruction]

def conjunctionGraph : 𝚺₁.Semisentence 3 := conjunctionBlueprint.resultDef |>.rew (Rew.subst ![#0,#2,#1])

instance conjunction_defined : 𝚺₁-Function₂ (conjunction : V → V → V) via conjunctionGraph := .mk fun v => by
  simp [conjunctionGraph,conjunction,conjunctionConstruction.result_defined_iff,Matrix.constant_eq_singleton]

instance conjunction_definable : 𝚺₁-Function₂ (conjunction : V → V → V) :=
  conjunction_defined.to_definable

theorem conjunction_formula (K : V) (hp : ∀ j < lh K, IsFormula ℒₒᵣ (znth K j)) :
    ∀ i ≤ lh K, IsFormula ℒₒᵣ (conjunction K i) := by
  intro i
  induction i using paInd
  · arith_def
  case z => intro _; simp
  case step j ih =>
    intro hj
    rw [conjunction_succ]
    have hlt := lt_of_lt_of_le (lt_add_one j) hj
    simpa using And.intro (hp j hlt) (ih hlt.le)

def fullConjunction (K : V) : V := conjunction K (lh K)

/-- Same underlying ordinary PA proof code, with the internally generated
conjunction explicitly used as the antecedent. We do not assume this is
equivalent to the independent parameterized extension proof checker. -/
def FromPremiseConjunction (K w : V) : Prop :=
  (𝗣𝗔 : ArithmeticTheory).Provable (qqOr (neg ℒₒᵣ (fullConjunction K)) w)

end
end PropSnd.NumeralRule.FinitePAProof
