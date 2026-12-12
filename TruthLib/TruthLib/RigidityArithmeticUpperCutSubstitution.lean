import TruthLib.RigidityArithmeticUpperCutDiagram

/-! Substitution of old coded terms into old coded formulas has exactly
the same output code in the language with a fresh predicate and cutoff
constant. This is internal syntax transport, including binders and
nonstandard formulas, rather than a metatheoretic quote principle. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem oldFunc_ {k f : M} (h : (ℒₒᵣ).IsFunc k f) : L.IsFunc k f := by
  simp [Language.IsFunc,Language.isFunc,Language.LORDefinable.func] at h ⊢
  tauto

private theorem oldRel_ {k r : M} (h : (ℒₒᵣ).IsRel k r) : L.IsRel k r := by
  simp [Language.IsRel,Language.isRel,Language.LORDefinable.rel] at h ⊢
  tauto

private theorem old_terms {n k v : M} (h : IsSemitermVec ℒₒᵣ k n v) : IsSemitermVec L k n v :=
  IsSemitermVec.iff.mpr ⟨h.lh, fun _ hi => (old_term (h.nth hi)).1⟩

private theorem bShiftVec_eq_of_pt {n k v : M} (h : IsSemitermVec ℒₒᵣ k n v)
    (ih : ∀ i < k, termBShift L v.[i] = termBShift ℒₒᵣ v.[i]) :
    termBShiftVec L k v = termBShiftVec ℒₒᵣ k v := by
  have hw := old_terms h
  apply nth_ext' k (by simp [hw.isUTerm]) (by simp [h.isUTerm])
  intro i hi
  simpa [hw.isUTerm,h.isUTerm,hi] using ih i hi

theorem old_term_bShift {n t : M} (ht : IsSemiterm ℒₒᵣ n t) :
    termBShift L t = termBShift ℒₒᵣ t := by
  apply IsSemiterm.sigma1_induction (L := ℒₒᵣ)
    (P := fun t => termBShift L t = termBShift ℒₒᵣ t)
    (by definability) ?_ ?_ ?_ _ ht
  · simp
  · simp
  · intro k f v hf hv ih
    simp [oldFunc_ hf,hf,(old_terms hv).isUTerm,hv.isUTerm,bShiftVec_eq_of_pt hv ih]

private theorem substVec_eq_of_pt {n k v : M} (w : M) (h : IsSemitermVec ℒₒᵣ k n v)
    (ih : ∀ i < k, termSubst L w v.[i] = termSubst ℒₒᵣ w v.[i]) :
    termSubstVec L k w v = termSubstVec ℒₒᵣ k w v := by
  have hw := old_terms h
  apply nth_ext' k (by simp [hw.isUTerm]) (by simp [h.isUTerm])
  intro i hi
  simpa [hw.isUTerm,h.isUTerm,hi] using ih i hi

theorem old_term_subst {n t : M} (w : M) (ht : IsSemiterm ℒₒᵣ n t) :
    termSubst L w t = termSubst ℒₒᵣ w t := by
  apply IsSemiterm.sigma1_induction (L := ℒₒᵣ)
    (P := fun t => termSubst L w t = termSubst ℒₒᵣ w t)
    (by definability) ?_ ?_ ?_ _ ht
  · simp
  · simp
  · intro k f v hf hv ih
    simp [oldFunc_ hf,hf,(old_terms hv).isUTerm,hv.isUTerm,substVec_eq_of_pt w hv ih]

theorem old_terms_qVec {n m w : M} (h : IsSemitermVec ℒₒᵣ n m w) :
    qVec L w = qVec ℒₒᵣ w := by
  unfold qVec
  rw [h.lh, bShiftVec_eq_of_pt h (fun i hi => old_term_bShift (h.nth hi))]

theorem old_formula_subst {n p m w : M} (hp : IsSemiformula ℒₒᵣ n p)
    (hw : IsSemitermVec ℒₒᵣ n m w) : subst L w p = subst ℒₒᵣ w p := by
  revert m w
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R v hR hv m w hw
    have he := substVec_eq_of_pt w hv (fun i hi => old_term_subst w (hv.nth hi))
    simp [oldRel_ hR,hR,(old_terms hv).isUTerm,hv.isUTerm,he]
  · intro n k R v hR hv m w hw
    have he := substVec_eq_of_pt w hv (fun i hi => old_term_subst w (hv.nth hi))
    simp [oldRel_ hR,hR,(old_terms hv).isUTerm,hv.isUTerm,he]
  · intros; simp
  · intros; simp
  · intro n p q hp hq ihp ihq m w hw
    simp [(old_formula hp).1.isUFormula,(old_formula hq).1.isUFormula,
      hp.isUFormula,hq.isUFormula,ihp hw,ihq hw]
  · intro n p q hp hq ihp ihq m w hw
    simp [(old_formula hp).1.isUFormula,(old_formula hq).1.isUFormula,
      hp.isUFormula,hq.isUFormula,ihp hw,ihq hw]
  · intro n p hp ih m w hw
    simp [(old_formula hp).1.isUFormula,hp.isUFormula,old_terms_qVec hw,ih hw.qVec]
  · intro n p hp ih m w hw
    simp [(old_formula hp).1.isUFormula,hp.isUFormula,old_terms_qVec hw,ih hw.qVec]

theorem old_formula_neg {n p : M} (hp : IsSemiformula ℒₒᵣ n p) :
    neg L p = neg ℒₒᵣ p := by
  apply IsSemiformula.sigma1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R v hR hv
    simp [oldRel_ hR,hR,(old_terms hv).isUTerm,hv.isUTerm]
  · intro n k R v hR hv
    simp [oldRel_ hR,hR,(old_terms hv).isUTerm,hv.isUTerm]
  · simp
  · simp
  · intro n p q hp hq ihp ihq
    simp [(old_formula hp).1.isUFormula,(old_formula hq).1.isUFormula,
      hp.isUFormula,hq.isUFormula,ihp,ihq]
  · intro n p q hp hq ihp ihq
    simp [(old_formula hp).1.isUFormula,(old_formula hq).1.isUFormula,
      hp.isUFormula,hq.isUFormula,ihp,ihq]
  · intro n p hp ih
    simp [(old_formula hp).1.isUFormula,hp.isUFormula,ih]
  · intro n p hp ih
    simp [(old_formula hp).1.isUFormula,hp.isUFormula,ih]

end TruthLib.RigidityArithmeticUpper.CutLanguage
