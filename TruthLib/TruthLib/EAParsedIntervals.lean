import TruthLib.EATypedPrefix

/-! Interval and scope lemmas over the internally parsed token table. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Row j lies in the subtree whose root is row i. -/
def InTree (s i j : V) : Prop := j ≤ i ∧ endpoint s i ≤ j+1

theorem inTree_locallyDelta0 : LocallyDelta0Rel (InTree (V := V) s) := by
  exact (LocallyDelta0.le (.var 1) (.var 0)).and
    (LocallyDelta0.le (endpoint_locallyDelta0.comp₂ (.const s) (.var 0))
      (LocallyDelta0Function.add_one (.var 1)))

private theorem left_add_one {s i : V} (hi : 0 < i) : left s i+1 = i :=
  sub_add_self_of_le (pos_iff_one_le.mp hi)

private theorem right_add_one {s i : V} (hu : 1 < endpoint s (left s i)) :
    (right s i+1)+1 = endpoint s (left s i) := by
  rw [add_assoc]
  change endpoint s (left s i)-2 + (1+1) = endpoint s (left s i)
  rw [one_add_one_eq_two]
  apply sub_add_self_of_le
  rw [← one_add_one_eq_two]
  exact lt_iff_succ_le.mp hu

theorem inTree_unary {s i j : V} (hi : 0 < i) (ha : arity s i = 1) :
    InTree s i j ↔ j = i ∨ InTree s (left s i) j := by
  have he : endpoint s i = endpoint s (left s i) :=
    EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 ha hi
  constructor
  · intro h
    rcases le_iff_lt_or_eq.mp h.1 with hj | rfl
    · right
      refine ⟨?_,he ▸ h.2⟩
      rw [← left_add_one (s := s) hi] at hj
      exact lt_succ_iff_le.mp hj
    · exact .inl rfl
  · rintro (rfl | hl)
    · exact ⟨le_rfl,endpoint_le _ _⟩
    · exact ⟨hl.1.trans (left_lt hi).le,he.symm ▸ hl.2⟩

theorem inTree_binary {s i j : V} (hi : 0 < i) (ha : arity s i = 2)
    (hu : 1 < endpoint s (left s i)) :
    InTree s i j ↔ j = i ∨ InTree s (left s i) j ∨ InTree s (right s i) j := by
  have he : endpoint s i = endpoint s (right s i) :=
    EAPrefixEndpoints.endpoint_binary arity arity_locallyDelta0 ha hi hu
  have hcut := right_add_one hu
  constructor
  · intro h
    rcases le_iff_lt_or_eq.mp h.1 with hj | rfl
    · have hl : j ≤ left s i := by
        rw [← left_add_one (s := s) hi] at hj
        exact lt_succ_iff_le.mp hj
      by_cases hc : endpoint s (left s i) ≤ j+1
      · exact .inr (.inl ⟨hl,hc⟩)
      · apply Or.inr ∘ Or.inr
        refine ⟨?_,he ▸ h.2⟩
        have hh := lt_of_not_ge hc
        rw [← hcut] at hh
        exact lt_succ_iff_le.mp (lt_of_add_lt_add_right hh)
    · exact .inl rfl
  · rintro (rfl | hl | hr)
    · exact ⟨le_rfl,endpoint_le _ _⟩
    · refine ⟨hl.1.trans (left_lt hi).le,?_⟩
      rw [he]
      exact (endpoint_le _ _).trans
        ((le_of_lt (show right s i + 1 < endpoint s (left s i) by rw [← hcut]; exact lt_add_one _)).trans hl.2)
    · exact ⟨hr.1.trans (right_lt hi hu).le,he.symm ▸ hr.2⟩

theorem inTree_binary_disjoint {s i j : V} (hu : 1 < endpoint s (left s i)) :
    InTree s (left s i) j → InTree s (right s i) j → False := by
  intro hl hr
  have hh : j+1 < endpoint s (left s i) :=
    (add_le_add_left hr.1 1).trans_lt (by rw [← right_add_one hu]; exact lt_add_one _)
  exact (not_lt_of_ge hl.2) hh

/-- Every row of an accepted subtree is accepted and stays inside it. -/
theorem parsed_nested (s : V) :
    ∀ i, sort s i ≠ 0 → ∀ j ≤ i, endpoint s i ≤ j+1 →
      sort s j ≠ 0 ∧ endpoint s i ≤ endpoint s j := by
  let P (i : V) := sort s i ≠ 0 → ∀ j ≤ i, endpoint s i ≤ j+1 →
    sort s j ≠ 0 ∧ endpoint s i ≤ endpoint s j
  have hP : LocallyDelta0Pred P := by
    let e (i : Fin 2) := endpoint_locallyDelta0.comp₂ (.const s) (.var i)
    let q (i : Fin 2) := (LocallyDelta0.eq (sort_locallyDelta0.comp₂ (.const s) (.var i)) (.const 0)).not
    have hrest := LocallyDelta0.ball_le_function (LocallyDelta0Function.var (V := V) (0 : Fin 1))
      ((LocallyDelta0.le (e 1) (LocallyDelta0Function.add_one (.var 0))).imp
        ((q 0).and (LocallyDelta0.le (e 1) (e 0))))
    exact ((LocallyDelta0.eq (sort_locallyDelta0.comp₂ (.const s) (.var 0)) (.const 0)).not).imp hrest
  apply LocallyDelta0Pred.order_induction hP
  intro i ih hv j hj hEnd
  have hI : InTree s i j := ⟨hj,hEnd⟩
  rcases sort_branch hv with h | h | h
  · have he : endpoint s i = i+1 := EAPrefixEndpoints.endpoint_leaf arity arity_locallyDelta0 h
    have hJI : i ≤ j := le_of_add_le_add_right (he ▸ hEnd)
    have heq : j = i := le_antisymm hj hJI
    exact heq.symm ▸ ⟨hv,le_rfl⟩
  · rcases h with ⟨hi,ha,hs⟩
    rcases (inTree_unary hi ha).mp hI with rfl | hl
    · exact ⟨hv,le_rfl⟩
    · have hR := ih _ (left_lt hi) hs _ hl.1 hl.2
      have he : endpoint s i = endpoint s (left s i) :=
        EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 ha hi
      exact ⟨hR.1,he.symm ▸ hR.2⟩
  · rcases h with ⟨hi,ha,hu,hl,hr⟩
    rcases (inTree_binary hi ha hu).mp hI with rfl | hL | hR
    · exact ⟨hv,le_rfl⟩
    · have hLH := ih _ (left_lt hi) hl _ hL.1 hL.2
      have he : endpoint s i = endpoint s (right s i) :=
        EAPrefixEndpoints.endpoint_binary arity arity_locallyDelta0 ha hi hu
      have hrl : endpoint s (right s i) ≤ endpoint s (left s i) :=
        (endpoint_le _ _).trans (le_of_lt (by rw [← right_add_one hu]; exact lt_add_one _))
      exact ⟨hLH.1,he.symm ▸ hrl.trans hLH.2⟩
    · have hRH := ih _ (right_lt hi hu) hr _ hR.1 hR.2
      have he : endpoint s i = endpoint s (right s i) :=
        EAPrefixEndpoints.endpoint_binary arity arity_locallyDelta0 ha hi hu
      exact ⟨hRH.1,he.symm ▸ hRH.2⟩

end TruthLib.EATypedPrefix
