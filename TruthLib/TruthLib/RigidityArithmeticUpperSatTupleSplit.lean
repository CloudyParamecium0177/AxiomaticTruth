import TruthLib.RigidityArithmeticUpperSatBinder

/-! Arithmetic splitting of a coded block at an arbitrary internal
cut, required to validate merged same-polarity quantifier blocks. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem append_split_at {w k : M} (hk : k ≤ len w) :
    ∃ u v, len u = k ∧ w = append u v := by
  suffices ∀ w : M, ∀ k ≤ len w, ∃ u v, len u = k ∧ w = append u v from this w k hk
  apply adjoin_ISigma1.sigma1_succ_induction
  · definability
  · intro k hk
    have he : k=0 := by simpa using hk
    subst k
    exact ⟨0,0,by simp⟩
  · intro x w ih k hk
    rcases zero_or_succ k with rfl | ⟨j,rfl⟩
    · exact ⟨0,x ∷ w,by simp⟩
    · obtain ⟨u,v,hu,hv⟩ := ih j (by simpa using hk)
      exact ⟨x ∷ u,v,by simp [hu,hv]⟩

theorem append_split_unique {u v s t : M} (h : append u v = append s t) (hL : len u = len s) :
    u=s ∧ v=t := by
  have hu : u=s := by
    apply nth_ext hL
    intro i hi
    rw [←append_nth_new u v i hi, h, append_nth_new s t i (hL ▸ hi)]
  subst s
  have hV : len v = len t := by simpa [append_len] using congrArg len h
  refine ⟨rfl,nth_ext hV ?_⟩
  intro i _
  rw [←append_nth_old u v i,h,append_nth_old u t i]

theorem exists_tuple_product (k l : M) (P : M → Prop) :
    (∃ w : M, len w = k+l ∧ P w) ↔
      ∃ u v : M, len u=k ∧ len v=l ∧ P (append u v) := by
  constructor
  · rintro ⟨w,hw,hP⟩
    obtain ⟨u,v,hu,hv⟩ := append_split_at (w := w) (k := k) (by rw [hw]; exact le_add_right le_rfl)
    have hlen := congrArg len hv
    rw [append_len,hw,hu] at hlen
    exact ⟨u,v,hu, (add_left_cancel hlen).symm,hv ▸ hP⟩
  · rintro ⟨u,v,hu,hv,hP⟩
    exact ⟨append u v,by simp [append_len,hu,hv],hP⟩

theorem forall_tuple_product (k l : M) (P : M → Prop) :
    (∀ w : M, len w = k+l → P w) ↔
      ∀ u v : M, len u=k → len v=l → P (append u v) := by
  constructor
  · intro h u v hu hv
    exact h _ (by simp [append_len,hu,hv])
  · intro h w hw
    obtain ⟨u,v,hu,hv⟩ := append_split_at (w := w) (k := k) (by rw [hw]; exact le_add_right le_rfl)
    have hlen := congrArg len hv
    rw [append_len,hw,hu] at hlen
    exact hv.symm ▸ h u v hu (add_left_cancel hlen).symm

end TruthLib.RigidityArithmeticUpper.SatBlock
