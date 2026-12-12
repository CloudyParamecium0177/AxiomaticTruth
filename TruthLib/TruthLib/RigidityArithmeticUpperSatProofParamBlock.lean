import TruthLib.RigidityArithmeticUpperSatProofBoundShift
import AlphaCentauri.Bootstrapping.Proof.UniversalClosure

/-! Arbitrary-internal-length quantifier introduction with ambient
parameters. Unlike the upstream closed-body block rule, this tracks
the remaining free names through every eigenvariable introduction.
This is used by the packed tuple proof with the vector variable
still free as an ambient parameter. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 450000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private def closingCoordinates (m i v : M) : Prop :=
  len v = m ∧ ∀ x < m, (x<i → v.[x] = ^#x) ∧ (i≤x → v.[x] = ^&(x-i))

private theorem exists_closingCoordinates (m i : M) : ∃ v, closingCoordinates m i v := by
  obtain ⟨v, hvl, hv⟩ := sigmaOne_skolem_vec
    (R := fun x y : M => (x<i → y = ^#x) ∧ (i≤x → y = ^&(x-i))) (by definability) (l := m)
    (fun x _ => by
      by_cases h : x<i
      · exact ⟨^#x, fun _ => rfl, fun he => absurd h (not_lt.mpr he)⟩
      · exact ⟨^&(x-i), fun he => (h he).elim, fun _ => rfl⟩)
  exact ⟨v,hvl,hv⟩

private theorem closingCoordinates_typed {m i v : M} (h : closingCoordinates m i v) :
    IsSemitermVec ℒₒᵣ m i v := by
  refine IsSemitermVec.iff.mpr ⟨h.1,?_⟩
  intro x hx
  rcases lt_or_ge x i with he | he
  · simp [(h.2 x hx).1 he,he]
  · simp [(h.2 x hx).2 he]

private theorem open_shifted_closingCoordinates {m i v v' r : M}
    (hr : IsSemiformula ℒₒᵣ m r) (hv : closingCoordinates m i v)
    (hv' : closingCoordinates m (i+1) v') :
    free ℒₒᵣ (qqAlls (subst ℒₒᵣ v' r) i) =
      qqAlls (subst ℒₒᵣ v (shift ℒₒᵣ r)) i := by
  have hv's := closingCoordinates_typed hv'
  obtain ⟨u,hul,hu₁,hu₂⟩ := exists_vec_bvar_term i (^&0:M)
  have hus : IsSemitermVec ℒₒᵣ (i+1) i u := IsSemitermVec.iff.mpr ⟨hul,fun x hx => by
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hx) with h | rfl
    · simp [hu₁ x h,h]
    · simp [hu₂]⟩
  rw [free_qqAlls (hr.subst hv's).isUFormula hul hu₁ hu₂,
    shift_substs hr hv's,substs_substs hr.shift hus hv's.termShiftVec]
  congr 2
  apply nth_ext' m (by simp [hv's.termShiftVec.isUTerm]) hv.1
  intro x hx
  rw [nth_termSubstVec hv's.termShiftVec.isUTerm hx,nth_termShiftVec hv's.isUTerm hx]
  rcases lt_trichotomy x i with hxi | rfl | hxi
  · rw [(hv'.2 x hx).1 (lt_trans hxi (by simp)),termShift_bvar,termSubst_bvar,hu₁ x hxi,
      (hv.2 x hx).1 hxi]
  · rw [(hv'.2 x hx).1 (by simp),termShift_bvar,termSubst_bvar,hu₂,(hv.2 x hx).2 le_rfl,tsub_self]
  · obtain ⟨j,rfl⟩ := exists_add_of_le (succ_le_iff_lt.mpr hxi)
    rw [(hv'.2 _ hx).2 (by simp),termShift_fvar,termSubst_fvar,(hv.2 _ hx).2 (by simp)]
    congr 1
    rw [add_tsub_cancel_left,add_assoc,add_tsub_cancel_left,add_comm]

private theorem derive_native_all_step {T : ArithmeticTheory} [T.Δ₁] {p q : M}
    (hp : IsSemiformula ℒₒᵣ 1 p) (hq : IsSemiformula ℒₒᵣ 1 q)
    (h : Derivable T (insert (neg ℒₒᵣ (free ℒₒᵣ q)) ({free ℒₒᵣ p} : M))) :
    Derivable T (insert (neg ℒₒᵣ (^∀ q)) ({^∀ p} : M)) := by
  have he : substs1 ℒₒᵣ ^&0 (neg ℒₒᵣ (shift ℒₒᵣ q)) = neg ℒₒᵣ (free ℒₒᵣ q) :=
    substs_neg hq.shift (m := 0) (by simp)
  rw [neg_all hq.isUFormula]
  apply Derivable.all_m (p := p) (by simp)
  apply Derivable.ex_m (p := neg ℒₒᵣ (shift ℒₒᵣ q)) (t := ^&0) ?_ (by simp)
  · rw [he]
    apply Derivable.wk ?_ ?_ h
    · simp [hp,hq]
    · intro x hx
      grind [mem_bitInsert_iff,mem_singleton_iff]
  · simp [shift_neg hq,shift_exs hq.neg.isUFormula]

/-- Native covariance of a universal block with ambient parameters.
The open premise explicitly shifts each existing free name by k,
then inserts the fresh names 0,...,k-1 in the bound slots. -/
theorem derive_qqAlls_parametric {T : ArithmeticTheory} [T.Δ₁] {m p q : M}
    (hp : IsSemiformula ℒₒᵣ m p) (hq : IsSemiformula ℒₒᵣ m q)
    (h : Derivable T (insert (neg ℒₒᵣ (subst ℒₒᵣ (fvarVec m) (shiftBy m q)))
      ({subst ℒₒᵣ (fvarVec m) (shiftBy m p)} : M))) :
    Derivable T (insert (neg ℒₒᵣ (qqAlls q m)) ({qqAlls p m} : M)) := by
  suffices ∀ i≤m, ∃ v, closingCoordinates m i v ∧
      Derivable T (insert (neg ℒₒᵣ (qqAlls (subst ℒₒᵣ v (shiftBy (m-i) q)) i))
        ({qqAlls (subst ℒₒᵣ v (shiftBy (m-i) p)) i} : M)) by
    obtain ⟨v,hv,hd⟩ := this m le_rfl
    simp only [tsub_self,shiftBy_zero] at hd
    have hvm := closingCoordinates_typed hv
    rwa [subst_eq_self hp hvm (fun x hx => (hv.2 x hx).1 hx),
      subst_eq_self hq hvm (fun x hx => (hv.2 x hx).1 hx)] at hd
  intro i
  induction i using ISigma1.sigma1_succ_induction
  · unfold closingCoordinates
    definability
  case zero =>
    intro _
    exact ⟨fvarVec m,⟨len_fvarVec m,fun x hx => ⟨by simp,fun _ => by simp [nth_fvarVec m x hx]⟩⟩,
      by simpa using h⟩
  case succ i ih =>
    intro hi
    obtain ⟨v,hv,hd⟩ := ih (le_trans (by simp : i ≤ i+1) hi)
    obtain ⟨v',hv'⟩ := exists_closingCoordinates m (i+1)
    have hT := closingCoordinates_typed hv'
    have hs (r : M) (hr : IsSemiformula ℒₒᵣ m r) :
        IsSemiformula ℒₒᵣ 1 (qqAlls (subst ℒₒᵣ v' (shiftBy (m-(i+1)) r)) i) :=
      IsSemiformula.qqAlls (by simpa [add_comm] using (shiftBy_semiformula hr _).subst hT)
    have hlt : i < m := lt_iff_succ_le.mpr hi
    have hsub : m-(i+1)+1 = m-i := by
      simpa using sub_succ_add_succ hlt (0:M)
    refine ⟨v',hv',?_⟩
    rw [qqAlls_succ,qqAlls_succ]
    apply derive_native_all_step (hs p hp) (hs q hq)
    rw [open_shifted_closingCoordinates (shiftBy_semiformula hp _) hv hv',
      open_shifted_closingCoordinates (shiftBy_semiformula hq _) hv hv',
      ←shiftBy_succ,←shiftBy_succ,hsub]
    exact hd


private theorem derive_native_all_step_context {T : ArithmeticTheory} [T.Δ₁] {p q r : M}
    (hp : IsSemiformula ℒₒᵣ 1 p) (hq : IsSemiformula ℒₒᵣ 1 q)
    (hr : IsSemiformula ℒₒᵣ 0 r)
    (h : Derivable T (insert (shift ℒₒᵣ r)
      (insert (neg ℒₒᵣ (free ℒₒᵣ q)) ({free ℒₒᵣ p} : M)))) :
    Derivable T (insert r (insert (neg ℒₒᵣ (^∀ q)) ({^∀ p} : M))) := by
  have he : substs1 ℒₒᵣ ^&0 (neg ℒₒᵣ (shift ℒₒᵣ q)) = neg ℒₒᵣ (free ℒₒᵣ q) :=
    substs_neg hq.shift (m := 0) (by simp)
  rw [neg_all hq.isUFormula]
  apply Derivable.all_m (p := p) (by simp)
  apply Derivable.ex_m (p := neg ℒₒᵣ (shift ℒₒᵣ q)) (t := ^&0) ?_ (by simp)
  · rw [he]
    apply Derivable.wk ?_ ?_ h
    · simp [hp,hq,hr]
    · intro x hx
      simp only [mem_bitInsert_iff,mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inr (shift_mem_setShift (by simp)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · simp [shift_neg hq,shift_exs hq.neg.isUFormula]

/-- Native block introduction preserving one arbitrary ambient context formula.
The premise shifts its free names away from the block's fresh names;
the output keeps its original code literally unchanged. -/
theorem derive_qqAlls_parametric_context {T : ArithmeticTheory} [T.Δ₁] {m p q r : M}
    (hp : IsSemiformula ℒₒᵣ m p) (hq : IsSemiformula ℒₒᵣ m q) (hr : IsSemiformula ℒₒᵣ 0 r)
    (h : Derivable T (insert (shiftBy m r) (insert (neg ℒₒᵣ (subst ℒₒᵣ (fvarVec m) (shiftBy m q)))
      ({subst ℒₒᵣ (fvarVec m) (shiftBy m p)} : M)))) :
    Derivable T (insert r (insert (neg ℒₒᵣ (qqAlls q m)) ({qqAlls p m} : M))) := by
  suffices ∀ i≤m, ∃ v, closingCoordinates m i v ∧
      Derivable T (insert (shiftBy (m-i) r)
        (insert (neg ℒₒᵣ (qqAlls (subst ℒₒᵣ v (shiftBy (m-i) q)) i))
          ({qqAlls (subst ℒₒᵣ v (shiftBy (m-i) p)) i} : M))) by
    obtain ⟨v,hv,hd⟩ := this m le_rfl
    simp only [tsub_self,shiftBy_zero] at hd
    have hvm := closingCoordinates_typed hv
    rwa [subst_eq_self hp hvm (fun x hx => (hv.2 x hx).1 hx),
      subst_eq_self hq hvm (fun x hx => (hv.2 x hx).1 hx)] at hd
  intro i
  induction i using ISigma1.sigma1_succ_induction
  · unfold closingCoordinates
    definability
  case zero =>
    intro _
    exact ⟨fvarVec m,⟨len_fvarVec m,fun x hx => ⟨by simp,fun _ => by simp [nth_fvarVec m x hx]⟩⟩,
      by simpa using h⟩
  case succ i ih =>
    intro hi
    obtain ⟨v,hv,hd⟩ := ih (le_trans (by simp : i ≤ i+1) hi)
    obtain ⟨v',hv'⟩ := exists_closingCoordinates m (i+1)
    have hT := closingCoordinates_typed hv'
    have hs (p : M) (hp : IsSemiformula ℒₒᵣ m p) :
        IsSemiformula ℒₒᵣ 1 (qqAlls (subst ℒₒᵣ v' (shiftBy (m-(i+1)) p)) i) :=
      IsSemiformula.qqAlls (by simpa [add_comm] using (shiftBy_semiformula hp _).subst hT)
    have hlt : i < m := lt_iff_succ_le.mpr hi
    have hsub : m-(i+1)+1 = m-i := by
      simpa using sub_succ_add_succ hlt (0:M)
    refine ⟨v',hv',?_⟩
    rw [qqAlls_succ,qqAlls_succ]
    apply derive_native_all_step_context (hs p hp) (hs q hq) (shiftBy_semiformula hr _)
    rw [open_shifted_closingCoordinates (shiftBy_semiformula hp _) hv hv',
      open_shifted_closingCoordinates (shiftBy_semiformula hq _) hv hv',
      ←shiftBy_succ,←shiftBy_succ,←shiftBy_succ,hsub]
    exact hd

end TruthLib.RigidityArithmeticUpper.SatBlock
