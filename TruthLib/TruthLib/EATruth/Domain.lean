import TruthLib.EATruth.Clauses

/-!
# The legal domain of binary satisfaction over EA

The six clauses mention canonical assignment codes. A dense valuation
is only an alternate way of *accessing* one of those codes. The results
below characterize exactly the information needed to pass from dense
access back to a typed predicate, including at a vacuous binder.
-/
namespace TruthLib.EATruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open EACanonicalDenseRead EAPaperInstanceGraphClosing EAFixedGraphDisquotation
open EAFixedGraphWords EAFieldLexer EAPaperInstanceGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- No density assumption on a model or on a predicate: the image of
restriction is exactly all legal assignment codes. -/
theorem legal_iff_assignment (s a : V) :
    Legal s a (root s) ↔ FormulaWord s ∧ ∃ e, assign s e = a := by
  constructor
  · intro h
    have hn : 0 < EA.lh (rawTokens s) := h.1 ▸ zero_le.trans_lt (lt_add_one _)
    have hc := complete_of_nonempty hn
    refine ⟨⟨_, hc, hn, ?_, ?_⟩, inflateRaw s a, assign_inflate ⟨h.2.2.2.1,h.2.2.2.2⟩⟩
    · rw [← rawTokens_of_complete hc]
      exact h.2.2.1
    · rw [← rawTokens_of_complete hc]
      exact h.2.1
  · rintro ⟨hs,e,rfl⟩
    exact assign_legal hs

/-- Given an actual dense reader, transfer the clauses back to canonical
codes if it reads D at every restriction. This agreement is only needed
at legal formulas; arbitrary dense readers need not have this property. -/
theorem canonical_of_dense {D R : V → V → Prop}
    (access : ∀ {s}, FormulaWord s → ∀ e, D s (assign s e) ↔ R s e)
    (cs : RawCS R wordValue densePut) : CanonicalCS D := by
  have atCode {s a : V} (hs : FormulaWord s) (ha : Legal s a (root s)) :
      D s a ↔ R s (inflateRaw s a) :=
    (read_inflate ha).symm.trans (access hs _)
  constructor
  · intro s t a hs ht ha
    rw [atCode (legal_eql hs ht) ha, cs.eql _ _ _ hs ht]
  · intro p a hp ha
    rw [atCode (legal_neg hp) ha, cs.neg _ _ hp, access hp]
  · intro p q a hp hq ha
    rw [atCode (legal_meet hp hq) ha, cs.meet _ _ _ hp hq, access hp, access hq]
  · intro p q a hp hq ha
    rw [atCode (legal_join hp hq) ha, cs.join _ _ _ hp hq, access hp, access hq]
  · intro x p a hp ha
    rw [atCode (legal_ex x hp) ha, cs.ex _ _ _ hp]
    exact exists_congr fun _ => (access hp _).symm
  · intro x p a hp ha
    rw [atCode (legal_all x hp) ha, cs.all _ _ _ hp]
    exact forall_congr' fun _ => (access hp _).symm

theorem canonical_iff_dense (D : V → V → Prop) :
    CanonicalCS D ↔ RawCS (read D) wordValue densePut :=
  ⟨fun h => h.toRawCS, canonical_of_dense (fun _ _ => Iff.rfl)⟩

/-- Every legal reading has one and only one *typed representative*.
The representative and the source are required to agree on legal
inputs; equality with the original predicate needs its own typing law. -/
theorem unique_typed_extension {D : V → V → Prop} (h : CanonicalCS D) :
    ∃! C : V → V → Prop, TypedCanonicalCS C ∧
      ∀ s a, Legal s a (root s) → (C s a ↔ D s a) := by
  let C := fun s a => Legal s a (root s) ∧ D s a
  have agree (s a : V) (hsa : Legal s a (root s)) : C s a ↔ D s a :=
    and_iff_right hsa
  refine ⟨C, ⟨⟨fun _ _ hsa => hsa.1, ?_⟩, agree⟩, ?_⟩
  · exact canonical_of_dense (fun hs _ => agree _ _ (assign_legal hs)) h.toRawCS
  · rintro Q ⟨hq,hqd⟩
    funext s a
    apply propext
    constructor
    · intro hq'
      have legal := hq.typed _ _ hq'
      exact ⟨legal,(hqd s a legal).mp hq'⟩
    · exact fun hc => (hqd s a hc.1).mpr hc.2

/-- Agreement on all dense readings determines *typed* relations, not
just their values on a selected set of standard assignment sequences. -/
theorem typed_ext {D E : V → V → Prop} (hD : TypedCanonicalCS D)
    (hE : TypedCanonicalCS E)
    (h : ∀ s, FormulaWord s → ∀ e, read D s e ↔ read E s e) : D = E := by
  apply (unique_typed_extension hE.clauses).unique
  · refine ⟨hD, ?_⟩
    intro s a ha
    obtain ⟨hs,e,rfl⟩ := (legal_iff_assignment s a).mp ha
    exact h s hs e
  · exact ⟨hE,fun _ _ _ => Iff.rfl⟩

end TruthLib.EATruth
