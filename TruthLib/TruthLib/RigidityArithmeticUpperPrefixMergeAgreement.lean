import TruthLib.RigidityArithmeticUpperPrefixSlots
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.PairingAssignment

/-! Native assignments ordered by consumed binder positions. The invariant
uses all coherent triples, not a choice of external assignment functions. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem stage_output_step (v w k : M) :
    ∃ e, output (stage v w (k+1)) = concat (output (stage v w k)) e := by
  rw [stage_succ]
  unfold step
  split_ifs <;> exact ⟨_,output_state _ _ _⟩

theorem stage_output_prefix (v w a b q : M) (hab : a ≤ b)
    (hq : q < len (output (stage v w a))) :
    (output (stage v w b)).[q] = (output (stage v w a)).[q] := by
  suffices ∀ b a q : M, a ≤ b → q < len (output (stage v w a)) →
      (output (stage v w b)).[q] = (output (stage v w a)).[q] from this b a q hab hq
  suffices ∀ b a q : M, a ≤ b → q < len (output (stage v w a)) →
      q < len (output (stage v w b)) ∧
      (output (stage v w b)).[q] = (output (stage v w a)).[q]
    from fun b a q hab hq => (this b a q hab hq).2
  apply ISigma1.pi1_succ_induction
  · definability
  · intro a q ha hq
    have e : a = 0 := le_antisymm ha zero_le
    simp_all
  · intro b ih a q hle hq
    rcases lt_or_eq_of_le hle with hlt | rfl
    · obtain ⟨hl,he⟩ := ih a q (lt_succ_iff_le.mp hlt) hq
      obtain ⟨e,hr⟩ := stage_output_step v w b
      rw [hr,concat_nth_lt _ _ hl,he]
      simpa using hl.trans (lt_add_one (len (output (stage v w b))))
    · exact ⟨hq,rfl⟩

theorem stage_position_left (v w k a : M) (hk : k ≤ len v+len w)
    (ha : a < left (stage v w k)) : position (schedule v w) a < k := by
  obtain ⟨j,hj,hj'⟩ := (stage_covers v w k).1 a ha
  have hjk : j < k := (stage_consumption v w k hk).2.2.2 ▸ hj
  have he := stage_output_prefix v w k (len v+len w) j hk hj
  change (schedule v w).[j] = _ at he
  have hx : slot (schedule v w).[j] = a := by rw [he,hj',slot_entry]
  have hjs : j < len (schedule v w) := by rw [schedule_len]; exact hjk.trans_le hk
  obtain ⟨hm,heq⟩ := position_spec (schedule v w) a ⟨j,hjs,hx⟩
  have eq := schedule_slot_injective hm hjs (heq.trans hx.symm)
  rwa [eq]

theorem stage_position_right (v w k a : M) (hk : k ≤ len v+len w)
    (ha : a < right (stage v w k)) : position (schedule v w) (len v+a) < k := by
  obtain ⟨j,hj,hj'⟩ := (stage_covers v w k).2 a ha
  have hjk : j < k := (stage_consumption v w k hk).2.2.2 ▸ hj
  have he := stage_output_prefix v w k (len v+len w) j hk hj
  change (schedule v w).[j] = _ at he
  have hx : slot (schedule v w).[j] = len v+a := by rw [he,hj',slot_entry]
  have hjs : j < len (schedule v w) := by rw [schedule_len]; exact hjk.trans_le hk
  obtain ⟨hm,heq⟩ := position_spec (schedule v w) (len v+a) ⟨j,hjs,hx⟩
  have eq := schedule_slot_injective hm hjs (heq.trans hx.symm)
  rwa [eq]

/-- The first old free variable following the already consumed left/right
binders corresponds to the same ambient assignment value. Absolute
outer binder ordinals count in the opposite direction from the decoded
de Bruijn assignments. -/
def Agree (v w n k s l r : M) : Prop :=
  let i := left (stage v w k)
  let j := right (stage v w k)
  let o := schedule v w
  (∀ a < n, (dec l).[i+a] = (dec s).[k+a] ∧ (dec r).[j+a] = (dec s).[k+a]) ∧
  (∀ a < i, (dec l).[i-(a+1)] = (dec s).[k-(position o a+1)]) ∧
  (∀ a < j, (dec r).[j-(a+1)] = (dec s).[k-(position o (len v+a)+1)])

theorem agree_zero (v w n s : M) : Agree v w n 0 s s s := by
  simp [Agree]


theorem stage_next (v w k : M) (hk : k < len v+len w) :
    let z := stage v w k
    let z' := stage v w (k+1)
    (left z < len v ∧ left z' = left z+1 ∧ right z' = right z ∧
      (schedule v w).[k] = entry (left z) v.[left z]) ∨
    (right z < len w ∧ left z' = left z ∧ right z' = right z+1 ∧
      (schedule v w).[k] = entry (len v+right z) w.[right z]) := by
  have hk' := lt_iff_succ_le.mp hk
  obtain ⟨hl,hr,hs,ho⟩ := stage_consumption v w k hk.le
  have hn := (stage_consumption v w (k+1) hk').2.2.2
  have he := stage_output_prefix v w (k+1) (len v+len w) k hk' (by rw [hn]; exact lt_add_one k)
  change (schedule v w).[k] = (output (stage v w (k+1))).[k] at he
  dsimp only
  rw [stage_succ] at he ⊢
  unfold step at he ⊢
  split_ifs at he ⊢ with h
  · simp only [left_state,right_state,output_state] at he ⊢
    rw [concat_nth_len' _ _ ho] at he
    refine Or.inl ⟨?_,trivial,trivial,he⟩
    rcases h with h | ⟨h,_⟩
    · have er := le_antisymm hr h
      rw [←hs,er] at hk
      exact lt_of_add_lt_add_right hk
    · exact h
  · simp only [left_state,right_state,output_state] at he ⊢
    rw [concat_nth_len' _ _ ho] at he
    exact Or.inr ⟨lt_of_not_ge (fun hh => h (Or.inl hh)),trivial,trivial,he⟩

private theorem exact_position {v w k j : M} (hk : k < len v+len w)
    (hj : slot (schedule v w).[k] = j) : position (schedule v w) j = k := by
  have hb : k < len (schedule v w) := by simpa [schedule_len]
  obtain ⟨he,hs⟩ := position_spec (schedule v w) j ⟨k,hb,hj⟩
  exact schedule_slot_injective he hb (hs.trans hj.symm)

private theorem reverse_grow {k a : M} (ha : a < k) :
    k+1-(a+1) = k-(a+1)+1 := by
  have h : a+1 ≤ k := lt_iff_succ_le.mp ha
  calc
    k+1-(a+1) = (k-(a+1)+1+(a+1))-(a+1) := by rw [add_right_comm,Arithmetic.sub_add_self_of_le h]
    _ = k-(a+1)+1 := by simp

theorem agree_left_step {v w n k s l r : M} (hk : k < len v+len w)
    (hi : left (stage v w (k+1)) = left (stage v w k)+1)
    (hj : right (stage v w (k+1)) = right (stage v w k))
    (he : (schedule v w).[k] = entry (left (stage v w k)) v.[left (stage v w k)])
    (h : Agree v w n k s l r) (u : M) :
    Agree v w n (k+1) (ppair u s) (ppair u l) r := by
  unfold Agree at h ⊢
  dsimp only at h ⊢
  rw [hi,hj]
  refine ⟨?_,?_,?_⟩
  · intro a ha
    simpa [add_right_comm _ 1 a] using h.1 a ha
  · intro a ha
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ha) with ha | rfl
    · rw [reverse_grow ha, reverse_grow (stage_position_left v w k a hk.le ha)]
      simpa using h.2.1 a ha
    · rw [exact_position hk (by rw [he,slot_entry])]
      simp
  · intro a ha
    rw [reverse_grow (stage_position_right v w k a hk.le ha)]
    simpa using h.2.2 a ha

theorem agree_right_step {v w n k s l r : M} (hk : k < len v+len w)
    (hi : left (stage v w (k+1)) = left (stage v w k))
    (hj : right (stage v w (k+1)) = right (stage v w k)+1)
    (he : (schedule v w).[k] = entry (len v+right (stage v w k)) w.[right (stage v w k)])
    (h : Agree v w n k s l r) (u : M) :
    Agree v w n (k+1) (ppair u s) l (ppair u r) := by
  unfold Agree at h ⊢
  dsimp only at h ⊢
  rw [hi,hj]
  refine ⟨?_,?_,?_⟩
  · intro a ha
    simpa [add_right_comm _ 1 a] using h.1 a ha
  · intro a ha
    rw [reverse_grow (stage_position_left v w k a hk.le ha)]
    simpa using h.2.1 a ha
  · intro a ha
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ha) with ha | rfl
    · rw [reverse_grow ha, reverse_grow (stage_position_right v w k a hk.le ha)]
      simpa using h.2.2 a ha
    · rw [exact_position hk (by rw [he,slot_entry])]
      simp

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
