import TruthLib.RigidityArithmeticUpperPrefixCutSemantics

/-! Canonicalize a Π-leading prefix without capturing ambient variables,
using the already certified arbitrary-prefix merge against `∃⊤`. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper TruthLib.RigidityArithmeticUpper.RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def dummy (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : M :=
  0 ∷ (0:M)

@[simp] theorem dummy_len : len (dummy M) = 1 := by simp [dummy]

theorem stage_dummy_one (w : M) :
    stage (dummy M) w 1 = state 1 0 (concat 0 (entry 0 0)) := by
  rw [show (1:M) = 0+1 by simp,stage_succ,stage_zero]
  unfold step
  split_ifs with h
  · simp [dummy]
  · exact (h (Or.inr (by simp [dummy]))).elim

theorem stage_dummy_left (w k : M) (h₁ : 1 ≤ k) (hk : k ≤ 1+len w) :
    left (stage (dummy M) w k) = 1 := by
  suffices ∀ k, 1 ≤ k → k ≤ 1+len w → left (stage (dummy M) w k) = 1 from this k h₁ hk
  apply ISigma1.sigma1_succ_induction
  · definability
  · simp
  · intro i ih hsi h
    rcases eq_zero_or_pos i with rfl | hi
    · simp [stage_dummy_one]
    have e := ih (pos_iff_one_le.mp hi) ((lt_add_one i).le.trans h)
    have hi' : i < len (dummy M)+len w := by rwa [dummy_len,lt_iff_succ_le]
    rcases stage_next (dummy M) w i hi' with ⟨hi,_,_,_⟩ | ⟨_,hstep,_,_⟩
    · simp [e] at hi
    · exact hstep.trans e

theorem tags_schedule_dummy (w : M) : tags (schedule (dummy M) w) = 0 ∷ w := by
  apply nth_ext
  · simp [tags_len,schedule_len,add_comm]
  · intro i hi
    rw [tags_len] at hi
    rw [tags_nth hi]
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · have h1 : (1:M) ≤ len (dummy M)+len w := by simp
      have ht : (0:M) < len (output (stage (dummy M) w 1)) := by simp [stage_dummy_one]
      have h := stage_output_prefix (dummy M) w 1 (len (dummy M)+len w) 0 h1 ht
      change (schedule (dummy M) w).[0] = _ at h
      simp [h,stage_dummy_one]
    · have hi' : i+1 < len (dummy M)+len w := by rwa [schedule_len] at hi
      have hle : i+1 ≤ 1+len w := by simpa only [dummy_len] using hi'.le
      have hh := stage_dummy_left w (i+1) (le_add_self) hle
      have hcons := (stage_consumption (dummy M) w (i+1) hi'.le).2.2.1
      have hr : right (stage (dummy M) w (i+1)) = i := by
        rw [hh,add_comm 1] at hcons
        exact add_right_cancel hcons
      rcases stage_next (dummy M) w (i+1) hi' with ⟨hh',_,_,_⟩ | ⟨_,_,_,he⟩
      · simp only [hh,dummy_len,_root_.lt_irrefl] at hh'
      · rw [he,tag_entry,hr]; simp

noncomputable def canonicalize (v p n : M) : M := mergedAnd (dummy M) v n (^⊤) p

theorem canonicalize_below {c v n p : M} (hc : 1 ≤ c) (hv : Bits v)
    (hRank : sigmaRank v ≤ c) (hp : IsSemiformula ℒₒᵣ (len v+n) p) (hb : IsBounded p) :
    PrenexBelow c n (canonicalize v p n) := by
  have hl := (show IsSemiformula ℒₒᵣ (len (dummy M)+n) (^⊤) from by simp).subst
    (leftMatrix_slots (dummy M) v n)
  have hr := hp.subst (rightMatrix_slots (dummy M) v n)
  have hbL : IsBounded (leftBody (dummy M) v n (^⊤)) := by simp [leftBody]
  have hbR := hb.subst (rightMatrix_slots (dummy M) v n) hp
  refine ⟨0 ∷ v,_,by simp [hv],IsBounded.and_iff.mpr ⟨hbL,hbR⟩,?_,?_,
    prepend_exists_sigmaRank_le v c hc hRank⟩
  · rw [show n+len (0 ∷ v) = len (dummy M)+len v+n by simp; ac_rfl]
    exact IsSemiformula.and.mpr ⟨hl,hr⟩
  · simp only [canonicalize,mergedAnd,tags_schedule_dummy,rightBody]

variable (T : Theory CutLanguage.L) [T.Δ₁]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hT : ∀ q ∈ T.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))
local notation "Sat" => RelativeHenkinSatisfies T ι hι ind oracle

include hT hA h0 in
theorem canonicalize_satisfaction {v p n s : M} (hp : IsSemiformula ℒₒᵣ (len v+n) p) :
    Sat (canonicalize v p n) n s ↔ Sat (wrap v p) n s := by
  have hTop : T.internalize M ⊢ (⊤ : Formula M CutLanguage.L) := by simp
  have hTop' := relativeHenkinSet_of_internal_proof T ι hι ind oracle hT hA h0 hTop
  have hx : Sat (wrap (dummy M) (^⊤)) n s := by
    simp [dummy]
    apply (relativeHenkinSatisfies_exs_iff T ι hι ind oracle hT hA h0
      (show IsSemiformula CutLanguage.L (n+1) (^⊤) by simp) s).mpr
    refine ⟨0,?_⟩
    simpa [RelativeHenkinSatisfies] using hTop'
  simpa [canonicalize,hx] using
    CutReadout.mergedAnd_satisfaction T ι hι ind oracle hT hA h0
      (v := dummy M) (n := n) (s := s) (p := ^⊤) (by simp) hp

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
