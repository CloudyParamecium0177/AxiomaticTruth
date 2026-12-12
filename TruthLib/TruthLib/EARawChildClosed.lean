import TruthLib.EARawChildParse
import TruthLib.EASliceFreeSlots

/-! Boolean child graphs return actual closed, re-parsed raw formulas. -/
namespace TruthLib.EAPaperLeafChildGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem ClosedRoot.rawComplete {s i : V} (h : ClosedRoot s i) :
    RawComplete s (EA.lh (rawTokens s)) := by
  by_cases he : ∃ n, RawComplete s n
  · obtain ⟨n,hn⟩ := he
    rw [(rawTokens_spec hn).2.1]
    exact hn
  · have hz : rawTokens s = 0 := dite_eq_right he
    have hp := h.1
    rw [hz,show EA.lh (0:V) = 0 from EA.lh_empty] at hp
    exact ((lt_add_one i).not_ge (hp.symm ▸ zero_le)).elim

/-- Given an accepted, closed source subtree, its literally extracted word
is a closed raw formula and retains all its parsed tokens. -/
theorem subtreeWord_closed {s n i : V} (h : RawComplete s n) (hi : i < n)
    (hs : sort (rawTokens s) i = 2) (hf : ¬∃ x, FreeSlot (rawTokens s) i x) :
    let t := rawTokens s
    let z := subtreeWord s t n i
    let d := endpoint t i-1
    let c := i+1-d
    ClosedRoot z (c-1) ∧ TokenEmbedding (rawTokens z) t d ∧ d+(c-1)=i := by
  have ht : sort (rawTokens s) i ≠ 0 := by rw [hs]; simp
  obtain ⟨hr,he,hi',hs',hx⟩ := subtreeWord_reparse h hi ht
  have hh := (rawTokens_spec hr).2.1
  have hc : 0 < i+1-(endpoint (rawTokens s) i-1) := by
    by_contra hz
    have en : i+1-(endpoint (rawTokens s) i-1)=0 :=
      le_antisymm (le_of_not_gt hz) zero_le
    have hSorted : sort (rawTokens s) i ≠ 0 := by rw [hs]; simp
    have hd : (endpoint (rawTokens s) i-1)+1 = endpoint (rawTokens s) i :=
      sub_add_self_of_le (pos_iff_one_le.mp (endpoint_pos_of_sort _ _ hSorted))
    have hd' : i+1 ≤ endpoint (rawTokens s) i-1 := tsub_eq_zero_iff_le.mp en
    exact (lt_add_one (endpoint (rawTokens s) i-1)).not_ge
      (hd.symm ▸ (endpoint_le _ _).trans hd')
  have hf' : ¬∃ x, FreeSlot (rawTokens (subtreeWord s (rawTokens s) n i))
      (i+1-(endpoint (rawTokens s) i-1)-1) x := by
    rintro ⟨x,hx'⟩
    have hp : i+1-(endpoint (rawTokens s) i-1)-1 <
        EA.lh (rawTokens (subtreeWord s (rawTokens s) n i)) := hh.symm ▸ pred_lt_self_of_pos hc
    have hist : sort (rawTokens (subtreeWord s (rawTokens s) n i))
        (i+1-(endpoint (rawTokens s) i-1)-1) ≠ 0 := hs'.symm ▸ ht
    exact hf ⟨x,hi' ▸ he.freeSlot hp hist hx'⟩
  refine ⟨⟨?_,hs'.trans hs,hx,hf'⟩,he,hi'⟩
  exact (sub_add_self_of_le (pos_iff_one_le.mp hc)).trans hh.symm

private theorem boolArity {s i : V} (hs : sort s i ≠ 0) :
    (tag s i = 6 → arity s i = 1) ∧ (tag s i = 7 ∨ tag s i = 8 → arity s i = 2) := by
  have hn : arity s i ≠ 3 := fun h => hs (sort_invalid h)
  unfold arity at hn ⊢
  dsimp only at hn ⊢
  by_cases h1 : ¬ EA.Seq s ∨ EA.lh s ≤ i
  · simp [h1] at hn
  simp only [ite_eq_right h1] at hn ⊢
  by_cases h2 : (tag s i ≠ 1 ∧ tag s i ≠ 9 ∧ tag s i ≠ 10) ∧ name s i ≠ 0
  · simp [h2] at hn
  simp only [ite_eq_right h2]
  constructor
  · intro h
    simp [h]
  · rintro (h | h) <;> simp [h]

private theorem negClosedAt {s i : V} (hs : sort s i = 2) (ht : tag s i = 6)
    (hf : ¬∃ x, FreeSlot s i x) :
    left s i < i ∧ sort s (left s i) = 2 ∧ ¬∃ x, FreeSlot s (left s i) x := by
  have hv : sort s i ≠ 0 := by rw [hs]; simp
  have ha := (boolArity hv).1 ht
  rcases sort_branch hv with h0 | ⟨hp,_,_⟩ | ⟨_,h2,_⟩
  · rw [ha] at h0; simp at h0
  · refine ⟨left_lt hp,(sort_unary_formula hp ha (by simp [ht])).mp hs,?_⟩
    rintro ⟨x,j,hj,hx⟩
    have hb : ¬BindsAt s i x := by simp [BindsAt,ht]
    exact hf ⟨x,j,hj.trans (left_lt hp).le,
      (freeOcc_unary hp ha (by simp [ht])).mpr ⟨hx,hb⟩⟩
  · rw [ha] at h2; simp at h2

private theorem binaryClosedAt {s i : V} (hs : sort s i = 2)
    (ht : tag s i = 7 ∨ tag s i = 8) (hf : ¬∃ x, FreeSlot s i x) :
    (left s i < i ∧ sort s (left s i) = 2 ∧ ¬∃ x, FreeSlot s (left s i) x) ∧
    (right s i < i ∧ sort s (right s i) = 2 ∧ ¬∃ x, FreeSlot s (right s i) x) := by
  have hv : sort s i ≠ 0 := by rw [hs]; simp
  have ha := (boolArity hv).2 ht
  rcases sort_branch hv with h0 | ⟨_,h1,_⟩ | ⟨hp,_,hu,hl,hr⟩
  · rw [ha] at h0; simp at h0
  · rw [ha] at h1; simp at h1
  · have htags : ¬(tag s i = 3 ∨ tag s i = 4 ∨ tag s i = 5) := by
      rcases ht with h | h <;> simp [h]
    have hb (x : V) : ¬BindsAt s i x := by rcases ht with h | h <;> simp [BindsAt,h]
    have hnot : tag s i ≠ 1 := by rcases ht with h | h <;> simp [h]
    have hh := (sort_binary_formula hp ha ht hu).mp hs
    constructor
    · refine ⟨left_lt hp,hh.1,?_⟩
      rintro ⟨x,j,hj,hx⟩
      exact hf ⟨x,j,hj.trans (left_lt hp).le,
        (freeOcc_binary hp ha hu hnot (hb x) hl hr).mpr (.inl hx)⟩
    · refine ⟨right_lt hp hu,hh.2,?_⟩
      rintro ⟨x,j,hj,hx⟩
      exact hf ⟨x,j,hj.trans (right_lt hp hu).le,
        (freeOcc_binary hp ha hu hnot (hb x) hl hr).mpr (.inr hx)⟩

private theorem closedChild_exact {s i j : V} (h : ClosedRoot s i)
    (hj : j < i ∧ sort (rawTokens s) j = 2 ∧ ¬∃ x, FreeSlot (rawTokens s) j x) :
    ∃ k, ClosedRoot (subtreeWord s (rawTokens s) (EA.lh (rawTokens s)) j) k := by
  have hi : i < EA.lh (rawTokens s) := h.1 ▸ lt_add_one i
  obtain ⟨hz,_,_⟩ := subtreeWord_closed h.rawComplete (hj.1.trans hi) hj.2.1 hj.2.2
  exact ⟨_,hz⟩

theorem negChildGraph_closed (v : Fin 2 → V) (h : V ⊧/v negChildGraph) :
    ∃ k, ClosedRoot (v 1) k := by
  obtain ⟨i,hi,ht,hz⟩ := (negChildGraph_spec v).mp h
  exact hz.symm ▸ closedChild_exact hi (negClosedAt hi.2.1 ht hi.2.2.2)

theorem binaryLeftGraph_closed (v : Fin 2 → V) (h : V ⊧/v binaryLeftGraph) :
    ∃ k, ClosedRoot (v 1) k := by
  obtain ⟨i,hi,ht,hz⟩ := (binaryLeftGraph_spec v).mp h
  exact hz.symm ▸ closedChild_exact hi (binaryClosedAt hi.2.1 ht hi.2.2.2).1

theorem binaryRightGraph_closed (v : Fin 2 → V) (h : V ⊧/v binaryRightGraph) :
    ∃ k, ClosedRoot (v 1) k := by
  obtain ⟨i,hi,ht,hz⟩ := (binaryRightGraph_spec v).mp h
  exact hz.symm ▸ closedChild_exact hi (binaryClosedAt hi.2.1 ht hi.2.2.2).2

end TruthLib.EAPaperLeafChildGraph
