import TruthLib.EATruth.Domain

/-! A dense relation satisfying the six clauses descends to a unique typed
relation exactly when it ignores unused variable slots. There is no
assumption here that all dense relations enjoy this property. -/
namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open EACanonicalDenseRead EAPaperInstanceGraphClosing EAFixedGraphDisquotation
open EAFixedGraphWords EATruth EAFieldLexer EAPaperInstanceGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem dense_criterion {R : V → V → Prop} (cs : RawCS R wordValue densePut) :
    (∀ s, FormulaWord s → ∀ e f, (∀ x, x ∈ rawMask s → EA.znth e x = EA.znth f x) →
       (R s e ↔ R s f)) ↔
      ∃! D : V → V → Prop, TypedCanonicalCS D ∧
       ∀ s, FormulaWord s → ∀ e, read D s e ↔ R s e := by
  constructor
  · intro h
    let D := fun s a => Legal s a (root s) ∧ R s (inflateRaw s a)
    have he (s : V) (hs : FormulaWord s) (e : V) : read D s e ↔ R s e := by
      change (Legal s (assign s e) (root s) ∧ R s (inflateRaw s (assign s e))) ↔ R s e
      rw [and_iff_right (assign_legal hs)]
      apply h s hs
      intro x hx
      rw [inflateRaw_read hx]
      exact (assign_spec s e).2 x (rawMask_bound hx) hx
    have hd : TypedCanonicalCS D :=
      ⟨fun _ _ hh => hh.1, canonical_of_dense (fun hs e => he _ hs e) cs⟩
    refine ⟨D,⟨hd,he⟩,?_⟩
    rintro E ⟨hE,r⟩
    exact typed_ext hE hd (fun s hs e => (r s hs e).trans (he s hs e).symm)
  · rintro ⟨D,⟨_,r⟩,_⟩ s hs e f h
    rw [← r s hs e, ← r s hs f]
    unfold EACanonicalDenseRead.read
    rw [assign_congr h]

#print axioms dense_criterion
end TruthLib.PublicExamples
