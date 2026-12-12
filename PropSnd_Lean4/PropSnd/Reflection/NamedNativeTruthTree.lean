import PropSnd.Reflection.NamedNativeTruthChildren

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1000000

private noncomputable def heapStep (p s j : V) : V :=
  if j=0 then 0 else if j=1 then p else chartChild (nth s (j/2)) (j%2)

private instance heapStep_def : Language.DefinableFunction₃ ℒₒᵣ (heapStep (V:=V)) := by
  let P (v p s j : V) :=
    (j=0 ∧ v=0) ∨ (j=1 ∧ v=p) ∨ (j≠0 ∧ j≠1 ∧ v=chartChild (nth s (j/2)) (j%2))
  have d : Language.DefinableRel₄ ℒₒᵣ P := by unfold P; arith_def
  apply d.of_iff
  intro v
  change v 0 = heapStep (v 1) (v 2) (v 3) ↔ P (v 0) (v 1) (v 2) (v 3)
  unfold P heapStep
  by_cases h0 : v 3 = 0
  · simp [h0]
  by_cases h1 : v 3 = 1 <;> simp [h0,h1]

private theorem heapStep_ext (p j s t : V)
    (h : ∀ i < j, nth s i = nth t i) : heapStep p s j = heapStep p t j := by
  unfold heapStep
  by_cases hj : j=0
  · simp [hj]
  have h2 : j < j*2 := by simpa [mul_two] using lt_add_of_pos_right j (pos_iff_ne_zero.mpr hj)
  simp [h _ (div_lt_of_lt_mul h2)]

private def Heap (p n s : V) : Prop :=
  len s = n ∧ ∀ j < n, nth s j = heapStep p s j

private instance heap_def (p : V) : Language.DefinableRel ℒₒᵣ (Heap p) := by
  unfold Heap
  arith_def

private theorem heap_ex (p : V) : ∀ n, ∃ s, Heap p n s := by
  apply paInd
  · arith_def
  · exact ⟨0,by simp [Heap]⟩
  · intro n hn
    obtain ⟨s,hs,hr⟩ := hn
    let a := heapStep p s n
    let t := concat s a
    have same : ∀ i < n, nth s i = nth t i := fun i hi => (concat_nth_lt _ _ (hs ▸ hi)).symm
    refine ⟨t,by simp [t,hs],?_⟩
    intro j hj
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with h | he
    · rw [← same j h,hr j h,heapStep_ext p j s t (fun i hi => same i (hi.trans h))]
    · subst j
      exact (concat_nth_len' s a hs).trans (heapStep_ext p n s t same)

private theorem heap_unique {p n s t : V} (hs : Heap p n s) (ht : Heap p n t) : s=t := by
  apply nth_ext (hs.1.trans ht.1.symm)
  suffices H : ∀ j < n, nth s j = nth t j from fun j hj => H j (hs.1 ▸ hj)
  apply paStrong
  · arith_def
  intro j ih hj
  rw [hs.2 j hj,ht.2 j hj]
  exact heapStep_ext p j s t (fun i hi => ih i hi (hi.trans hj))

noncomputable def chartHeap (p n : V) : V := Classical.choose (heap_ex p n)

private theorem chartHeap_spec (p n : V) : Heap p n (chartHeap p n) :=
  Classical.choose_spec (heap_ex p n)

instance chartHeap_def : Language.DefinableFunction₂ ℒₒᵣ (chartHeap (V:=V)) := by
  have d : Language.DefinableRel₃ ℒₒᵣ (fun s p n : V => Heap p n s) := by
    unfold Heap
    arith_def
  apply d.of_iff
  intro v
  change v 0 = chartHeap (v 1) (v 2) ↔ Heap (v 1) (v 2) (v 0)
  exact ⟨fun h => h.symm ▸ chartHeap_spec _ _,
    fun h => heap_unique h (chartHeap_spec _ _)⟩

@[simp] theorem chartHeap_root (p n : V) (hn : 1 < n) : nth (chartHeap p n) 1 = p := by
  rw [(chartHeap_spec _ _).2 1 hn]
  simp [heapStep]

theorem chartHeap_child {p n j side : V} (hj : 1 ≤ j) (hs : side < 2) (hn : j*2+side < n) :
    nth (chartHeap p n) (j*2+side) = chartChild (nth (chartHeap p n) j) side := by
  have h2 : (2:V) ≤ j*2+side := by
    exact (by simpa using mul_le_mul_of_nonneg_right hj (by simp : (0:V)≤2) : 2 ≤ j*2).trans le_self_add
  have h0 : (0:V) < j*2+side := (by simp : (0:V)<2).trans_le h2
  have h1 : (1:V) < j*2+side := (by simp : (1:V)<2).trans_le h2
  rw [(chartHeap_spec _ _).2 _ hn]
  simp [heapStep,h0.ne',h1.ne',div_mul_add _ _ hs,mod_mul_add_of_lt _ _ hs]

open private count_eq from PropSnd.Reflection.NamedNativeTruthShape
private theorem logicCount_zero : logicCount (0:V) = 0 := by rw [count_eq]; simp

private theorem count_child_le (p b : V) : logicCount (chartChild p b) ≤ logicCount p := by
  by_cases h : 0 < logicCount p
  · exact (chartChild_count p b h).le
  · rcases formulaCases p with ⟨l,r,rfl⟩ | ⟨q,rfl⟩ | ⟨q,s,rfl⟩ | ⟨x,q,rfl⟩ <;> simp_all
    simp [logicCount_zero]

private theorem chartHeap_nonroot {p n j : V} (hj : 1 < j) (hn : j<n) :
    nth (chartHeap p n) j = chartChild (nth (chartHeap p n) (j/2)) (j%2) := by
  rw [(chartHeap_spec _ _).2 _ hn]
  simp [heapStep,hj.ne',((by simp : (0:V)<1).trans hj).ne']

private theorem chartHeap_rank_bound (p n : V) : ∀ j < n,
    logicCount (nth (chartHeap p n) j) ≤ logicCount p := by
  apply paStrong
  · arith_def
  intro j ih hj
  by_cases h0 : j=0
  · subst j
    rw [(chartHeap_spec _ _).2 0 hj]
    simp [heapStep,logicCount_zero]
  by_cases h1 : j=1
  · subst j
    simp [chartHeap_root _ _ hj]
  have hp : 1 < j :=
    lt_of_le_of_ne (pos_iff_one_le.mp (pos_iff_ne_zero.mpr h0)) (Ne.symm h1)
  have h2 : j < j*2 := by simpa [mul_two] using lt_add_of_pos_right j (pos_iff_ne_zero.mpr h0)
  have hd : j/2<j := div_lt_of_lt_mul h2
  rw [chartHeap_nonroot hp hj]
  exact (count_child_le _ _).trans (ih _ hd (hd.trans hj))

private theorem lower_div_exp {j d : V} (h : Exp.exp (d+1) ≤ j) : Exp.exp d ≤ j/2 := by
  by_contra hn
  have hl : j/2 < Exp.exp d := lt_of_not_ge hn
  have hh := lt_mul_div j (by simp : (0:V)<2)
  rw [exp_succ] at h
  exact (not_lt_of_ge h) (hh.trans_le (mul_le_mul_of_nonneg_left (lt_iff_succ_le.mp hl) (zero_le _)))

/-- Every genuine node beyond the last required logical level is an atom.
No external finite depth and no bound on the Gödel codes of rewritten
children is built into this estimate. -/
theorem chartHeap_rank_tail (p n : V) : ∀ d ≤ logicCount p, ∀ j < n, Exp.exp d ≤ j →
    logicCount (nth (chartHeap p n) j)+d ≤ logicCount p := by
  apply paInd
  · arith_def
  · intro _ j hj _
    simpa using chartHeap_rank_bound p n j hj
  · intro d ih hd j hj hjd
    have h2 : (2:V) ≤ Exp.exp (d+1) := by
      rw [exp_succ]
      calc
        (2:V) = 2*1 := (mul_one _).symm
        _ ≤ 2*Exp.exp d :=
          mul_le_mul_of_nonneg_left (pos_iff_one_le.mp (exp_pos d)) (zero_le _)
    have hj1 : (1:V)<j := (by simp : (1:V)<2).trans_le (h2.trans hjd)
    have hp : Exp.exp d ≤ j/2 := lower_div_exp hjd
    have ihp := ih (le_self_add.trans hd) (j/2) ((div_le j 2).trans_lt hj) hp
    rw [chartHeap_nonroot hj1 hj]
    let q := nth (chartHeap p n) (j/2)
    by_cases hq : 0 < logicCount q
    · have h := chartChild_count q (j%2) hq
      have hh := add_le_add_right (lt_iff_succ_le.mp h) d
      rw [add_assoc,add_comm 1 d] at hh
      exact hh.trans ihp
    · have hz : logicCount q = 0 := le_antisymm (le_of_not_gt hq) (zero_le _)
      have hz' : logicCount (chartChild q (j%2)) = 0 :=
        le_antisymm ((count_child_le q (j%2)).trans hz.le) (zero_le _)
      change logicCount (chartChild q (j%2)) + (d+1) ≤ logicCount p
      simpa only [hz',zero_add] using hd

end PropSnd.Reflection
