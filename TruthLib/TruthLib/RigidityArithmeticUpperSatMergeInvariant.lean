import TruthLib.RigidityArithmeticUpperSatMergeProjectTail

/-! Exact Boolean-merge agreement on the final bounded matrices,
and its preservation when the three readers consume one block. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def TruthOp (meet : Bool) (P Q : Prop) : Prop := if meet then P ∧ Q else P ∨ Q

def MatrixMergeAgree (meet : Bool) (v w e f g r p q : M) : Prop :=
  ∀ t : M, len t = len v+len w →
    (BoundedSatisfied (append t e) r ↔
      TruthOp meet (BoundedSatisfied (append (projectLeft v w t) f) p)
        (BoundedSatisfied (append (projectRight v w t) g) q))

theorem matrixMergeAgree_step {meet : Bool} {b v w e f g r p q uₗ uᵣ : M}
    (hV : v=0 ∨ v.[0]=b) (hW : w=0 ∨ w.[0]=b)
    (hₗ : len uₗ = run b v) (hᵣ : len uᵣ = run b w)
    (h : MatrixMergeAgree meet v w e f g r p q) :
    MatrixMergeAgree meet (rest b v) (rest b w) (append (append uᵣ uₗ) e)
      (append uₗ f) (append uᵣ g) r p q := by
  intro t ht
  have ht' : len t = len (schedule (rest b v) (rest b w)) := by simpa [schedule_len] using ht
  have hn : len (append t (append uᵣ uₗ)) = len v+len w := by
    rw [append_len,append_len,ht,hᵣ,hₗ]
    nth_rw 1 [len_eq_runs_add_tail b v,len_eq_runs_add_tail b w]
    ac_rfl
  have hP := h (append t (append uᵣ uₗ)) hn
  rw [mergeProj_left_tail hV hW ht' hₗ hᵣ,mergeProj_right_tail hV hW ht' hᵣ] at hP
  simpa only [append_assoc] using hP

noncomputable def mergeMatrix (meet : Bool) (v w n p q : M) : M :=
  if meet then leftBody v w n p ^⋏ rightBody v w n q else leftBody v w n p ^⋎ rightBody v w n q

theorem matrixMergeAgree_initial (meet : Bool) {v w e p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+len e) p) (hq : IsSemiformula ℒₒᵣ (len w+len e) q)
    (hbp : IsBounded p) (hbq : IsBounded q) :
    MatrixMergeAgree meet v w e e e (mergeMatrix meet v w (len e) p q) p q := by
  intro t ht
  have hL := merge_left_matrix_readout ht hp hbp (e := e)
  have hR := merge_right_matrix_readout ht hq hbq (e := e)
  cases meet
  · have hPL := (hp.subst (leftMatrix_slots v w (len e))).isUFormula
    have hPR := (hq.subst (rightMatrix_slots v w (len e))).isUFormula
    have hBL := hbp.subst (leftMatrix_slots v w (len e)) hp
    have hBR := hbq.subst (rightMatrix_slots v w (len e)) hq
    simp only [mergeMatrix,TruthOp,Bool.false_eq_true,ite_false]
    have hor : BoundedSatisfied (append t e) (leftBody v w (len e) p ^⋎ rightBody v w (len e) q) ↔
        BoundedSatisfied (append t e) (leftBody v w (len e) p) ∨
          BoundedSatisfied (append t e) (rightBody v w (len e) q) :=
      BoundedSatisfied.or_iff hBL hPL hBR hPR
    exact hor.trans (or_congr hL hR)
  · simp only [mergeMatrix,TruthOp,ite_true,BoundedSatisfied.and_iff,hL,hR]

def PhaseAdmitted (b a v : M) : Prop :=
  Bits v ∧ (v=0 ∨ v.[0]=b) ∧ blocks v ≤ a

theorem phaseAdmitted_zero {b v : M} (h : PhaseAdmitted b 0 v) : v=0 := by
  apply Classical.byContradiction
  intro hv
  exact (not_lt_of_ge h.2.2) (blocks_positive_of_nonzero hv)

theorem phaseAdmitted_down {b b' a v : M}
    (hbb : (b=0 ∧ b'=1) ∨ (b=1 ∧ b'=0))
    (h : PhaseAdmitted b (a+1) v) : PhaseAdmitted b' a (rest b v) := by
  by_cases hv : v=0
  · simp [hv,PhaseAdmitted,Bits]
  have hvb := h.2.1.resolve_left hv
  have hb := rest_bits (b := b) h.1
  refine ⟨hb,?_,?_⟩
  · by_cases hz : rest b v = 0
    · exact Or.inl hz
    · apply Or.inr
      have hh := rest_head_mismatch b v hz
      have hpos : 0 < len (rest b v) := pos_iff_ne_zero.mpr
        (fun he => hz (len_zero_iff_eq_nil.mp he))
      rcases hbb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (hb 0 hpos).resolve_left hh
      · exact (hb 0 hpos).resolve_right hh
  · have hh := h.2.2
    rw [blocks_rest_match hv hvb] at hh
    exact le_of_add_le_add_right hh

theorem exists_product_truthOp (meet : Bool) (k l : M) (P Q : M → Prop) :
    (∃ t u : M, len t=k ∧ len u=l ∧ TruthOp meet (P t) (Q u)) ↔
      TruthOp meet (∃ t, len t=k ∧ P t) (∃ u, len u=l ∧ Q u) := by
  cases meet
  · simp only [TruthOp,Bool.false_eq_true,ite_false]
    constructor
    · rintro ⟨t,u,ht,hu,htt | huu⟩
      · exact Or.inl ⟨t,ht,htt⟩
      · exact Or.inr ⟨u,hu,huu⟩
    · rintro (⟨t,ht,hP⟩ | ⟨u,hu,hQ⟩)
      · exact ⟨t,repeatVec 0 l,ht,len_repeatVec _ _,Or.inl hP⟩
      · exact ⟨repeatVec 0 k,u,len_repeatVec _ _,hu,Or.inr hQ⟩
  · simp only [TruthOp,ite_true]
    constructor
    · rintro ⟨t,u,ht,hu,hP,hQ⟩
      exact ⟨⟨t,ht,hP⟩,⟨u,hu,hQ⟩⟩
    · rintro ⟨⟨t,ht,hP⟩,⟨u,hu,hQ⟩⟩
      exact ⟨t,u,ht,hu,hP,hQ⟩

theorem forall_product_truthOp (meet : Bool) (k l : M) (P Q : M → Prop) :
    (∀ t u : M, len t=k → len u=l → TruthOp meet (P t) (Q u)) ↔
      TruthOp meet (∀ t, len t=k → P t) (∀ u, len u=l → Q u) := by
  classical
  cases meet
  · simp only [TruthOp,Bool.false_eq_true,ite_false]
    constructor
    · intro h
      by_cases hp : ∀ t, len t=k → P t
      · exact Or.inl hp
      · obtain ⟨t,ht,hn⟩ := not_forall.mp hp |>.imp (fun t ht => Classical.not_imp.mp ht)
        exact Or.inr (fun u hu => (h t u ht hu).resolve_left hn)
    · rintro (h | h) t u ht hu
      · exact Or.inl (h t ht)
      · exact Or.inr (h u hu)
  · simp only [TruthOp,ite_true]
    constructor
    · intro h
      exact ⟨fun t ht => (h t (repeatVec 0 l) ht (len_repeatVec _ _)).1,
        fun u hu => (h (repeatVec 0 k) u (len_repeatVec _ _) hu).2⟩
    · rintro ⟨hP,hQ⟩ t u ht hu
      exact ⟨hP t ht,hQ u hu⟩

end TruthLib.RigidityArithmeticUpper.SatBlock
