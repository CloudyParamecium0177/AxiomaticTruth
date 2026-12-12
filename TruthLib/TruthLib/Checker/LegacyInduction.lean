module

public import Foundation.FirstOrder.Incompleteness.Definability

/-!
# The induction recognizer of the 4.24 PA checker on the modern syntax

The two primitive recursions are the old equations in
`PropSnd.Hilbert.PAInductionRecognizer`, not a test at standard indices.
The equivalence below is pointwise for **internal** codes, including malformed
inputs.  It does not identify the codes of the defining formulas.
-/

@[expose] public section

namespace TruthLib.Checker.Legacy
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def t0 : ArithmeticSemiterm ℕ 0 := ‘0’
def tnext : ArithmeticSemiterm ℕ 1 := ‘#0 + 1’

noncomputable def indBody (k : M) : M :=
  imp ℒₒᵣ (substs1 ℒₒᵣ ⌜t0⌝ k)
    (imp ℒₒᵣ (qqAll (imp ℒₒᵣ k (substs1 ℒₒᵣ ⌜tnext⌝ k))) (qqAll k))

noncomputable def indBodyGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y k. ∃ a, !(substs1Graph ℒₒᵣ) a ↑(Encodable.encode t0) k ∧
    ∃ s1, !(substs1Graph ℒₒᵣ) s1 ↑(Encodable.encode tnext) k ∧
    ∃ i1, !(impGraph ℒₒᵣ) i1 k s1 ∧
    ∃ qa1, !qqAllDef qa1 i1 ∧
    ∃ qak, !qqAllDef qak k ∧
    ∃ i2, !(impGraph ℒₒᵣ) i2 qa1 qak ∧
    !(impGraph ℒₒᵣ) y a i2”

instance indBody_defined : 𝚺ᴬ₁-Function₁ (indBody : M → M) via indBodyGraph :=
  .mk fun v ↦ by simp [indBodyGraph, indBody, Semiterm.quote_eq_encode, numeral_eq_natCast]

def allsBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y p. y = p”
  succ := .mkSigma “y prev i p. !qqAllDef y prev”

noncomputable def allsConstruction : PR.Construction M allsBlueprint where
  zero := fun a => a 0
  succ := fun _ _ p => qqAll p
  zero_defined := .mk fun _ => by simp [allsBlueprint]
  succ_defined := .mk fun _ => by simp [allsBlueprint]

noncomputable def allPrefix (b m : M) : M := allsConstruction.result ![b] m
def allPrefixGraph : 𝚺ᴬ₁.Semisentence 3 := allsBlueprint.resultDef.rew (Rew.subst ![#0,#2,#1])

def fvBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 0”
  succ := .mkSigma “y v i. ∃ x, !qqFvarDef x i ∧ !concatDef y v x”

noncomputable def fvConstruction : PR.Construction M fvBlueprint where
  zero := fun _ => 0
  succ := fun _ i v => concat v (^&i)
  zero_defined := .mk fun _ => by simp [fvBlueprint]
  succ_defined := .mk fun _ => by simp [fvBlueprint]

noncomputable def freeNames (m : M) : M := fvConstruction.result ![] m
def freeNamesGraph : 𝚺ᴬ₁.Semisentence 2 := fvBlueprint.resultDef


theorem allPrefix_eq (b m : M) : allPrefix b m = qqAlls b m := rfl
theorem freeNames_eq (m : M) : freeNames m = fvarVec m := rfl

private theorem singleton_code {k : ℕ} (t : ArithmeticSemiterm ℕ k) :
    ((substCode t : ℕ) : M) = adjoin (⌜t⌝ : M) 0 := by
  unfold substCode
  rw [← Semiterm.quote_eq_encode' (V := M) ![t]]
  simp [Matrix.constant_eq_singleton]
  rfl

theorem indBody_eq (k : M) : indBody k = indBodyVal k := by
  simp only [indBody, indBodyVal, singleton_code, substs1, t0, tnext]

/-- Bounded search over the prefix length, its stripped body, and the induction
matrix. The free slots in the stripped body are indexed in the order used by
Foundation's `fixitr`. -/
def Recognizes (p : M) : Prop :=
  ∃ m ≤ p, ∃ b ≤ p, p = allPrefix b m ∧ IsUFormula ℒₒᵣ b ∧
    shift ℒₒᵣ b = b ∧ bv ℒₒᵣ b = m ∧ ∃ k ≤ subst ℒₒᵣ (freeNames m) b,
      IsSemiformula ℒₒᵣ 1 k ∧ subst ℒₒᵣ (freeNames m) b = indBody k

noncomputable def recognizesFormula : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “p.
    ∃ m < p + 1, ∃ b < p + 1,
      !allPrefixGraph p b m ∧ !(isUFormula ℒₒᵣ).sigma b
      ∧ !(shiftGraph ℒₒᵣ) b b ∧ !(bvGraph ℒₒᵣ) m b
      ∧ ∃ fv, !freeNamesGraph fv m ∧ ∃ s, !(substsGraph ℒₒᵣ) s fv b
        ∧ ∃ k < s + 1, !(isSemiformula ℒₒᵣ).sigma 1 k ∧ !indBodyGraph s k”)
  (.mkPi “p.
    ∃ m < p + 1, ∃ b < p + 1,
      (∀ y, !allPrefixGraph y b m → y = p) ∧ !(isUFormula ℒₒᵣ).pi b
      ∧ (∀ y, !(shiftGraph ℒₒᵣ) y b → y = b)
      ∧ (∀ y, !(bvGraph ℒₒᵣ) y b → y = m)
      ∧ ∀ fv, !freeNamesGraph fv m → ∀ s, !(substsGraph ℒₒᵣ) s fv b
        → ∃ k < s + 1, !(isSemiformula ℒₒᵣ).pi 1 k ∧
          ∀ ib, !indBodyGraph ib k → s = ib”)


theorem recognizes_iff (p : M) : Recognizes p ↔ InductionR (fun _ ↦ True) p := by
  simp only [Recognizes, InductionR, allPrefix_eq, freeNames_eq, indBody_eq, true_and]

instance recognizes_defined :
    𝚫ᴬ₁-Predicate (Recognizes : M → Prop) via recognizesFormula := .mk
  ⟨fun v ↦ by
      simp [recognizesFormula, Bounding.HierarchySymbol.Semiformula.val_sigma,
        show allPrefixGraph = qqAllsDef from rfl, show freeNamesGraph = fvarVecDef from rfl,
        indBody_defined.iff, lt_succ_iff_le, eq_comm],
    fun v ↦ by
      simp [recognizesFormula, Bounding.HierarchySymbol.Semiformula.val_sigma,
        show allPrefixGraph = qqAllsDef from rfl, show freeNamesGraph = fvarVecDef from rfl,
        indBody_defined.iff, Recognizes, allPrefix_eq, freeNames_eq, lt_succ_iff_le, eq_comm]⟩

/-- Retain the two old search formulas, even though their extension is already known. -/
noncomputable abbrev inductionSchemeDeltaOne :
    (InductionScheme ℒₒᵣ (fun _ ↦ True)).Δ₁ where
  ch := recognizesFormula
  mem_iff φ := by
    exact ((recognizes_defined (M := ℕ)).df ![⌜φ⌝]).trans
      ((recognizes_iff _).trans (inductionR_quote_iff (S := fun _ ↦ True)
        (C := fun _ ↦ True) (fun _ ↦ Iff.rfl) φ))
  isDelta1 := Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
    fun M _ _ ↦ (recognizes_defined (M := M)).proper

end TruthLib.Checker.Legacy
