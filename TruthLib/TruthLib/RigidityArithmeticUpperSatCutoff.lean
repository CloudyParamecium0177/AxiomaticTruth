import TruthLib.RigidityArithmeticUpperSatBlock
import TruthLib.RigidityArithmeticUpperPrefixPolarity

/-! The actual first-block transition consumes precisely one unit of its
alternating cutoff, including a vacuous first slot when the head polarity
is opposite. The same result holds for either orientation. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def rest (b v : M) : M := takeLast v (len v-run b v)

@[simp] theorem rest_nil (b : M) : rest b (0:M) = 0 := by simp [rest]

theorem rest_len (b v : M) : len (rest b v) = len v-run b v :=
  len_takeLast (Arithmetic.sub_le_self _ _)

theorem run_zero_mismatch {b v : M} (h : v.[0] ≠ b) : run b v = 0 := by
  rcases nil_or_adjoin v with rfl | ⟨t,v,rfl⟩
  · simp
  · have ht : t ≠ b := by simpa using h
    simp [ht]

theorem rest_of_mismatch {b v : M} (h : v.[0] ≠ b) : rest b v = v := by
  simp [rest,run_zero_mismatch h]

theorem rest_cons_match (b v : M) : rest b (b ∷ v) = rest b v := by
  unfold rest
  rw [run_cons,if_pos rfl,len_adjoin,add_sub_add,takeLast_adjoin,if_neg]
  exact not_lt_of_ge (Arithmetic.sub_le_self _ _)

theorem rest_head (b v : M) (h : rest b v ≠ 0) : (rest b v).[0] = v.[run b v] := by
  have hpos : 0 < len (rest b v) := pos_iff_ne_zero.mpr (not_congr len_zero_iff_eq_nil |>.mpr h)
  rw [rest_len] at hpos
  have hrun : run b v < len v := by
    by_contra he
    have hz : len v-run b v = 0 := tsub_eq_zero_of_le (le_of_not_gt he)
    simp [hz] at hpos
  have hlen : len v-(run b v+1)+1 = len v-run b v := by
    simpa using (Arithmetic.sub_succ_add_succ hrun (0:M))
  have hl : len v-(run b v+1) < len v :=
    (lt_add_one _).trans_le (hlen.trans_le (Arithmetic.sub_le_self _ _))
  unfold rest
  rw [←hlen,takeLast_succ_of_lt hl,hlen,nth_adjoin_zero,
    Arithmetic.sub_remove_left (Arithmetic.sub_spec_of_ge hrun.le)]

theorem rest_head_mismatch (b v : M) (h : rest b v ≠ 0) : (rest b v).[0] ≠ b := by
  have hp : 0 < len (rest b v) := pos_iff_ne_zero.mpr (not_congr len_zero_iff_eq_nil |>.mpr h)
  rw [rest_len] at hp
  rw [rest_head b v h]
  apply run_boundary
  by_contra he
  simp [tsub_eq_zero_of_le (le_of_not_gt he)] at hp

theorem bits_takeLast {v k : M} (h : Bits v) : Bits (takeLast v k) := by
  suffices ∀ v : M, Bits v → Bits (takeLast v k) from this v h
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro b v ih h
    rw [takeLast_adjoin]
    split_ifs
    · exact h
    · exact ih ((bits_adjoin b v).mp h).2

theorem rest_bits {b v : M} (h : Bits v) : Bits (rest b v) :=
  bits_takeLast h

instance rest.definable : 𝚺ᴬ₁-Function₂ (rest : M → M → M) := by
  unfold rest
  definability

theorem blocks_rest_match {b v : M} (h₀ : v ≠ 0) (hh : v.[0] = b) :
    blocks v = blocks (rest b v)+1 := by
  suffices ∀ v : M, v ≠ 0 → v.[0]=b → blocks v = blocks (rest b v)+1 from this v h₀ hh
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro t v ih _ hh
    have h : t=b := by simpa using hh
    subst t
    rw [rest_cons_match,blocks_adjoin]
    by_cases he : v = 0
    · simp [he]
    · by_cases ht : v.[0]=b
      · simpa [he,ht] using ih he ht
      · rw [rest_of_mismatch ht]
        simp [he,Ne.symm ht]

theorem sigmaRank_rest {v : M} (h : Bits v) (hv : v ≠ 0) :
    sigmaRank v = piRank (rest 0 v)+1 := by
  have hvp : 0 < len v := pos_iff_ne_zero.mpr (not_congr len_zero_iff_eq_nil |>.mpr hv)
  rcases h 0 hvp with he | he
  · have hb := blocks_rest_match hv he
    have hh : rest (0:M) v = 0 ∨ (rest 0 v).[0] = 1 := by
      by_cases hr : rest (0:M) v = 0
      · exact Or.inl hr
      · have hp : 0 < len (rest (0:M) v) := pos_iff_ne_zero.mpr (not_congr len_zero_iff_eq_nil |>.mpr hr)
        exact Or.inr ((rest_bits (b := 0) h 0 hp).resolve_left (rest_head_mismatch 0 v hr))
    simpa [sigmaRank,piRank,he,hh] using hb
  · have he' : v.[0] ≠ 0 := by simp [he]
    simp [rest_of_mismatch he',sigmaRank,piRank,hv,he,he']

theorem piRank_rest {v : M} (h : Bits v) (hv : v ≠ 0) :
    piRank v = sigmaRank (rest 1 v)+1 := by
  have hvp : 0 < len v := pos_iff_ne_zero.mpr (not_congr len_zero_iff_eq_nil |>.mpr hv)
  rcases h 0 hvp with he | he
  · have he' : v.[0] ≠ 1 := by simp [he]
    simp [rest_of_mismatch he',sigmaRank,piRank,hv,he,he']
  · have hb := blocks_rest_match hv he
    have hh : rest (1:M) v = 0 ∨ (rest 1 v).[0] = 0 := by
      by_cases hr : rest (1:M) v = 0
      · exact Or.inl hr
      · have hp : 0 < len (rest (1:M) v) := pos_iff_ne_zero.mpr (not_congr len_zero_iff_eq_nil |>.mpr hr)
        exact Or.inr ((rest_bits (b := 1) h 0 hp).resolve_right (rest_head_mismatch 1 v hr))
    simpa [sigmaRank,piRank,he,hh] using hb

theorem sigmaRank_cutoff {a v : M} (h : Bits v) :
    sigmaRank v ≤ a+1 ↔ piRank (rest 0 v) ≤ a := by
  by_cases he : v=0
  · simp [he,sigmaRank,piRank]
  · simp [sigmaRank_rest h he]

theorem piRank_cutoff {a v : M} (h : Bits v) :
    piRank v ≤ a+1 ↔ sigmaRank (rest 1 v) ≤ a := by
  by_cases he : v=0
  · simp [he,sigmaRank,piRank]
  · simp [piRank_rest h he]

theorem sigmaRank_zero_iff {v : M} (h : Bits v) : sigmaRank v = 0 ↔ v = 0 := by
  by_cases he : v=0
  · simp [he,sigmaRank]
  · simp [he,sigmaRank_rest h he]

theorem piRank_zero_iff {v : M} (h : Bits v) : piRank v = 0 ↔ v = 0 := by
  by_cases he : v=0
  · simp [he,piRank]
  · simp [he,piRank_rest h he]

theorem transition_sigma_cutoff {a v e u w z : M} (hv : Bits v)
    (h : Transition 0 v e u w z) : sigmaRank v ≤ a+1 ↔ piRank w ≤ a := by
  rw [h.2.1]
  exact sigmaRank_cutoff hv

theorem transition_pi_cutoff {a v e u w z : M} (hv : Bits v)
    (h : Transition 1 v e u w z) : piRank v ≤ a+1 ↔ sigmaRank w ≤ a := by
  rw [h.2.1]
  exact piRank_cutoff hv

end TruthLib.RigidityArithmeticUpper.SatBlock
