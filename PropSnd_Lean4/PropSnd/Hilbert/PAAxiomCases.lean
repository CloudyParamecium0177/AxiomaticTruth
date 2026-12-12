import PropSnd.Hilbert.PADeltaOne

/-! # Internal axiom case analysis for the checked PA coding -/
namespace PropSnd.Hilbert.PAInductionRecognizer
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open HierarchySymbol.Semiformula

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗜𝚺₁]

private theorem listClass_iff (l : List (Sentence ℒₒᵣ)) (p : M) :
    Semiformula.Evalbm M ![p] (Theory.Δ₁.ofList l).ch.val ↔
      ∃ φ ∈ l, p = (⌜φ⌝ : M) := by
  induction l with
  | nil => change Semiformula.Evalbm M ![p] ⊥ ↔ _; simp
  | cons q l ih =>
    have he : (Theory.Δ₁.ofList (q :: l)).ch =
        (Theory.Δ₁.singleton q).ch ⋎ (Theory.Δ₁.ofList l).ch := rfl
    rw [he, val_or]
    have head : Semiformula.Evalbm M ![p] (Theory.Δ₁.singleton q).ch.val ↔ p = (⌜q⌝ : M) := by
      change Semiformula.Evalbm M ![p] “x. x = ↑(Encodable.encode q)” ↔ p = (⌜q⌝ : M)
      simp [Sentence.quote_eq_encode, numeral_eq_natCast]
    change (Semiformula.Evalbm M ![p] (Theory.Δ₁.singleton q).ch.val ∨
      Semiformula.Evalbm M ![p] (Theory.Δ₁.ofList l).ch.val) ↔ _
    change (Semiformula.Evalbm M ![p] (Theory.Δ₁.ofList l).ch.val ↔ _) at ih
    rw [head, ih]
    constructor
    · rintro (h | ⟨φ, hφ, h⟩)
      · exact ⟨q, by simp, h⟩
      · exact ⟨φ, by simp [hφ], h⟩
    · rintro ⟨φ, hm, h⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl h
      · exact Or.inr ⟨φ, hm, h⟩

/-- Every internally accepted PA axiom is either the numeral code of an
actual (finite-list) base axiom or an internally recognized induction
instance. There is no standardness premise on the induction matrix. -/
theorem mem_paDeltaOneClass_iff (p : M) :
    (letI := paDeltaOne
     p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class) ↔
      (∃ φ ∈ (𝗣𝗔⁻ : ArithmeticTheory), p = (⌜φ⌝ : M)) ∨ Recognizes p := by
  classical
  let l := PeanoMinus.finite.toFinset.toList
  have hl := listClass_iff (M := M) l p
  have hi := (recognizes_defined (M := M)).df ![p]
  change Semiformula.Evalbm M ![p]
    (((Theory.Δ₁.ofList l).ch ⋎ recognizesFormula).val) ↔ _
  rw [val_or]
  change (Semiformula.Evalbm M ![p] (Theory.Δ₁.ofList l).ch.val ∨
    Semiformula.Evalbm M ![p] recognizesFormula.val) ↔ _
  change (Semiformula.Evalbm M ![p] (Theory.Δ₁.ofList l).ch.val ↔ _) at hl
  rw [hl, hi]
  simp [l]

end PropSnd.Hilbert.PAInductionRecognizer
