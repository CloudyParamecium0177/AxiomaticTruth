import TruthLib.ModernBindFree
import TruthLib.ModernBoundScope

/-! # A genuinely closed code for the truth of an open formula at all assignments -/
namespace TruthLib.ModernOpenClosure
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PAAxiomPrefixes ModernBindFree
open FirstOrderReflection (universalBoundClosure universalBoundClosure_truth universalBoundClosure_sent tabCode tabCode_spec)
open Bootstrapping.Arithmetic (numeral)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Because the free-variable support is a coded finite set, its code
already exceeds all member indices. No cardinality bound is used. -/
noncomputable def freeArity (p : M) : M := freeVariables ℒₒᵣ p

instance freeArity_definable : 𝚺ᴬ₁-Function₁ (freeArity : M → M) := by
  unfold freeArity
  definability

noncomputable def openToBound (p : M) : M := bindFree (bvarVec 0 (freeArity p)) p

instance openToBound_definable : 𝚺ᴬ₁-Function₁ (openToBound : M → M) := by
  unfold openToBound
  definability

private theorem openVector_typed (m : M) : IsSemitermVec ℒₒᵣ m m (bvarVec 0 m) :=
  IsSemitermVec.bvarVec (by simp)

private theorem openVector_nth {i m : M} (hi : i < m) : (bvarVec 0 m).[i] = (^#i : M) := by
  rw [nth_bvarVec 0 m i hi, zero_add]

/-- The newly introduced bound slots cover all free names. -/
theorem openToBound_welltyped {p : M} (hp : IsFormula ℒₒᵣ p) :
    (ℒₒᵣ).IsSemisentence (freeArity p) (openToBound p) := by
  unfold openToBound
  let m := freeArity p
  have hv := openVector_typed m
  apply bindFree_closes (show 0 ≤ m from zero_le) hp (by simpa [hv.lh] using hv)
  · intro i hi
    rw [openVector_nth (by simpa [hv.lh] using hi), termShift_bvar]
  · intro i hi
    rw [hv.lh]
    exact lt_of_mem hi

/-- The closed reading matches any environment whose prefix supplies the
required entries, including arbitrary environment codes with default zero
outside their domain. -/
theorem openToBound_assign {p : M} (hp : IsFormula ℒₒᵣ p)
    {e v : M} (hv : len v = freeArity p)
    (he : ∀ i < freeArity p, v.[i] = e.[i]) :
    subst ℒₒᵣ (numeralVector v) (openToBound p) = fvAssign e p := by
  unfold openToBound
  let m := freeArity p
  have hw := openVector_typed m
  have hu : IsSemitermVec ℒₒᵣ m 0 (numeralVector v) := by simpa only [hv, m] using numeralVector_semiterVec v
  apply bindFree_roundtrip (show 0 ≤ m from zero_le) hp (by simpa [hw.lh] using hw) hu
  · simp
  · intro i hi
    have hm : i < m := by simpa [hw.lh] using hi
    rw [openVector_nth hm, termSubst_bvar, numeralVector_nth (by simpa [hv] using hm), he i hm]
  · intro i hi
    rw [hw.lh]
    exact lt_of_mem hi

/-- The formula code is uniform and arithmetic, and the only genuinely
unbounded quantifier in the added prefix is the outer guard bound. -/
noncomputable def closeOpen (p : M) : M :=
  universalBoundClosure (freeArity p) (openToBound p)

instance closeOpen_definable : 𝚺ᴬ₁-Function₁ (closeOpen : M → M) := by
  unfold closeOpen
  definability

theorem closeOpen_sentence {p : M} (hp : IsFormula ℒₒᵣ p) :
    (ℒₒᵣ).IsSentence (closeOpen p) :=
  universalBoundClosure_sent (openToBound_welltyped hp)

private noncomputable def entry (e i : M) : M := e.[i]

private instance entry_definable : 𝚺ᴬ₁-Function₂ (entry : M → M → M) := by
  unfold entry
  definability

theorem closeOpen_truth {T : M → Prop} (ind : PAInductionTruth.TraceInduction T)
    (top : T (^⊤ : M)) (bot : ¬T (^⊥ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (iffT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (Bootstrapping.iff ℒₒᵣ p q) ↔ (T p ↔ T q)))
    (allT : ∀ {p : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (T (qqAll p) ↔ ∀ a : M, T (substs1 ℒₒᵣ (numeral a) p)))
    (nltT : ∀ a b : M, T (Bootstrapping.Arithmetic.qqNLT (numeral a) (numeral b)) ↔ ¬a < b)
    {p : M} (hp : IsFormula ℒₒᵣ p) :
    T (closeOpen p) ↔ ∀ e : M, T (fvAssign e p) := by
  rw [closeOpen, universalBoundClosure_truth ind top bot orT negT iffT allT nltT (openToBound_welltyped hp)]
  constructor
  · intro h e
    let v := tabCode entry e (freeArity p)
    have hv := tabCode_spec entry e (freeArity p)
    rw [← openToBound_assign hp hv.1 hv.2]
    exact h v hv.1
  · intro h e he
    rw [openToBound_assign hp he (fun _ _ => rfl)]
    exact h e

end TruthLib.ModernOpenClosure
