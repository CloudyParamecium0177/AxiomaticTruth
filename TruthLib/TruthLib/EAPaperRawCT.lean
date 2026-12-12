import TruthLib.EAPaperTransferFixedGraphs
import TruthLib.EATruth.Raw
import TruthLib.EAFixedTemplateFree
import TruthLib.EABinderWord

/-! The guarded source CT interfaces use the same concrete EA packet codes and
fixed arithmetic child/instance graphs as the paper's F/G transfer. -/
namespace TruthLib.EAPaperRawCT
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperLeafChildGraph TruthLib.EAPaperInstanceGraph
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EAPaperTransferSyntax
open TruthLib.EASatisfactionTransfer TruthLib.EATypedPrefix TruthLib.EAFieldLexer
open TruthLib.EASuccessorNumeral

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem rel_J_exact (closed : Bool) (s a z : V) :
    (paperGraphs closed).instanceOf s a z ↔
    (closed=true → ClosedWitness a) ∧
    ∃ i, ClosedRoot s i ∧ (tag (rawTokens s) i=9 ∨ tag (rawTokens s) i=10) ∧
      z = substituteBody s i (witnessWord closed a) := by
  cases closed
  · have h := Jnum_exact (V := V) ![s,a,z]
    simpa [paperGraphs,J,witnessWord] using h
  · have h := Jterm_exact (V := V) ![s,a,z]
    simpa [paperGraphs,J,witnessWord] using h

theorem rel_J_at_root (closed : Bool) {s i : V} (hs : ClosedRoot s i)
    (ht : tag (rawTokens s) i=9 ∨ tag (rawTokens s) i=10) (a z : V) :
    (paperGraphs closed).instanceOf s a z ↔
      (closed=true → ClosedWitness a) ∧ z = substituteBody s i (witnessWord closed a) := by
  rw [rel_J_exact]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨j,hj,_,he⟩
    have eq : j=i := (root_eq hj).symm.trans (root_eq hs)
    rwa [eq] at he
  · exact fun h => ⟨i,hs,ht,h⟩

/-- Relational form of CT⁻, only for a certified parsed closed root and
with arithmetic graphs for the actual literals. Unrecognized packets are
not required to obey any of the compositional clauses. -/
structure GuardedCT (closed : Bool) (T : V → Prop) : Prop where
  typed : ∀ s, T s → SentenceWord s
  atom : ∀ s i, ClosedRoot s i → tag (rawTokens s) i=5 →
    (T s ↔ (paperGraphs closed).eqVal s)
  neg : ∀ s i, ClosedRoot s i → tag (rawTokens s) i=6 →
    (T s ↔ ¬∃ p, (paperGraphs closed).negChild s p ∧ T p)
  conj : ∀ s i, ClosedRoot s i → tag (rawTokens s) i=7 →
    (T s ↔ (∃ p, (paperGraphs closed).leftChild s p ∧ T p) ∧
            (∃ q, (paperGraphs closed).rightChild s q ∧ T q))
  disj : ∀ s i, ClosedRoot s i → tag (rawTokens s) i=8 →
    (T s ↔ (∃ p, (paperGraphs closed).leftChild s p ∧ T p) ∨
            (∃ q, (paperGraphs closed).rightChild s q ∧ T q))
  exs : ∀ s i, ClosedRoot s i → tag (rawTokens s) i=9 →
    (T s ↔ ∃ a p, (paperGraphs closed).instanceOf s a p ∧ T p)
  all : ∀ s i, ClosedRoot s i → tag (rawTokens s) i=10 →
    (T s ↔ ∀ a p, (paperGraphs closed).instanceOf s a p → T p)

theorem GuardedCT.exs_names {closed : Bool} {T : V → Prop} (h : GuardedCT closed T)
    {s i : V} (hs : ClosedRoot s i) (ht : tag (rawTokens s) i=9) :
    T s ↔ ∃ w, NameAllowed closed w ∧ T (substituteBody s i w) := by
  rw [h.exs _ _ hs ht]
  constructor
  · rintro ⟨a,p,hJ,hp⟩
    obtain ⟨ha,rfl⟩ := (rel_J_at_root closed hs (.inl ht) a p).mp hJ
    exact ⟨witnessWord closed a,allowed_for_witnessWord closed ha,hp⟩
  · rintro ⟨w,hw,hT⟩
    cases closed
    · obtain ⟨a,rfl⟩ := hw.2.resolve_left (by decide)
      exact ⟨a,_,(rel_J_at_root false hs (.inl ht) _ _).mpr ⟨by simp,rfl⟩,hT⟩
    · exact ⟨w,_,(rel_J_at_root true hs (.inl ht) _ _).mpr ⟨fun _ => hw.1,rfl⟩,hT⟩

theorem GuardedCT.all_names {closed : Bool} {T : V → Prop} (h : GuardedCT closed T)
    {s i : V} (hs : ClosedRoot s i) (ht : tag (rawTokens s) i=10) :
    T s ↔ ∀ w, NameAllowed closed w → T (substituteBody s i w) := by
  rw [h.all _ _ hs ht]
  constructor
  · intro hT w hw
    cases closed
    · obtain ⟨a,rfl⟩ := hw.2.resolve_left (by decide)
      exact hT a _ ((rel_J_at_root false hs (.inr ht) _ _).mpr ⟨by simp,rfl⟩)
    · exact hT w _ ((rel_J_at_root true hs (.inr ht) _ _).mpr ⟨fun _ => hw.1,rfl⟩)
  · intro hT a p hJ
    obtain ⟨ha,rfl⟩ := (rel_J_at_root closed hs (.inr ht) _ _).mp hJ
    exact hT _ (allowed_for_witnessWord closed ha)

end TruthLib.EAPaperRawCT
