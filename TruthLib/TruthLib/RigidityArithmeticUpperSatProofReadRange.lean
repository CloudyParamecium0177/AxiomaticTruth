import TruthLib.RigidityArithmeticUpperSatProofReadBind

/-! The simultaneous induction invariant tracks every smaller cutoff up to the requested internal bound. Empty mismatched polarities reduce to the matched case at the immediately smaller cutoff. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 550000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The arity N and largest cutoff A are kept fixed while the
induction removes input digits. Both quantifiers in the invariant
are bounded, including the quantifier over the smaller cutoffs. -/
def ReadRange (N A m v : M) : Prop :=
  Bits v → ∀ n ≤ N, n+len v=N → ∀ a ≤ A,
    (sigmaRank v ≤ a → NativeRead n (wrap v m) v m (sigmaReaderCode a)) ∧
    (sigmaRank (InternalPrefix.flip v) ≤ a → NativeRead n (wrap v m) v m (piReaderCode a))

theorem wrap_semisentence {v n m : M} (h : (ℒₒᵣ).IsSemisentence (n+len v) m) :
    (ℒₒᵣ).IsSemisentence n (wrap v m) := by
  apply Language.IsSemisentence.of_shift_eq ((wrap_semiformula _ _ _).mpr h.isSemiformula)
  rw [wrap_old_shift _ _ n h.isSemiformula,h.shift_eq]

theorem ReadRange.addSigma {N A m v : M} (h : ReadRange N A m v)
    (hm : (ℒₒᵣ).IsSemisentence N m) : ReadRange N A m (0 ∷ v) := by
  intro hv n _ hn
  have hV := (bits_adjoin _ _).mp hv |>.2
  have hn' : n+1+len v=N := by rw [←hn,len_adjoin]; ac_rfl
  have hN : n+1 ≤ N := by rw [←hn']; exact le_self_add
  have hp := wrap_semisentence (v:=v) (n:=n+1) (m:=m) (by rwa [hn'])
  have hσ : ∀ a≤A, sigmaRank (0 ∷ v)≤a →
      NativeRead n (wrap (0 ∷ v) m) (0 ∷ v) m (sigmaReaderCode a) := by
    intro a ha hr
    rcases zero_or_succ a with rfl|⟨i,rfl⟩
    · have he := (sigmaRank_zero_iff hv).mp (by simpa using hr)
      simp at he
    · have hr' : sigmaRank v ≤ i+1 := by
        rw [sigmaRank_cutoff hV]
        rw [sigmaRank_cutoff hv,rest_cons_match] at hr
        exact hr
      have hi := (h hV (n+1) hN hn' (i+1) ha).1 hr'
      simpa only [wrap_adjoin,ite_true] using nativeRead_sigma_bind hp hi
  intro a ha
  refine ⟨hσ a ha,?_⟩
  rw [sigmaRank_flip hv]
  intro hr
  rcases zero_or_succ a with rfl|⟨i,rfl⟩
  · have he := (piRank_zero_iff hv).mp (by simpa using hr)
    simp at he
  · rw [piRank_cutoff hv,rest_of_mismatch (by simp : (0 ∷ v).[0] ≠ 1)] at hr
    have hh : IsSemiformula ℒₒᵣ n (wrap (0 ∷ v) m) := by simp [hp.isSemiformula]
    exact nativeRead_pi_skip hh (hσ i ((lt_add_one _).le.trans ha) hr)

theorem ReadRange.addPi {N A m v : M} (h : ReadRange N A m v)
    (hm : (ℒₒᵣ).IsSemisentence N m) : ReadRange N A m (1 ∷ v) := by
  intro hv n _ hn
  have hV := (bits_adjoin _ _).mp hv |>.2
  have hn' : n+1+len v=N := by rw [←hn,len_adjoin]; ac_rfl
  have hN : n+1 ≤ N := by rw [←hn']; exact le_self_add
  have hp := wrap_semisentence (v:=v) (n:=n+1) (m:=m) (by rwa [hn'])
  have hπ : ∀ a≤A, piRank (1 ∷ v)≤a →
      NativeRead n (wrap (1 ∷ v) m) (1 ∷ v) m (piReaderCode a) := by
    intro a ha hr
    rcases zero_or_succ a with rfl|⟨i,rfl⟩
    · have he := (piRank_zero_iff hv).mp (by simpa using hr)
      simp at he
    · have hr' : sigmaRank (InternalPrefix.flip v) ≤ i+1 := by
        rw [sigmaRank_flip hV,piRank_cutoff hV]
        rw [piRank_cutoff hv,rest_cons_match] at hr
        exact hr
      have hi := (h hV (n+1) hN hn' (i+1) ha).2 hr'
      simpa using nativeRead_pi_bind hp hi
  intro a ha
  rw [sigmaRank_flip hv]
  refine ⟨?_,hπ a ha⟩
  intro hr
  rcases zero_or_succ a with rfl|⟨i,rfl⟩
  · have he := (sigmaRank_zero_iff hv).mp (by simpa using hr)
    simp at he
  · rw [sigmaRank_cutoff hv,rest_of_mismatch (by simp : (1 ∷ v).[0] ≠ 0)] at hr
    have hh : IsSemiformula ℒₒᵣ n (wrap (1 ∷ v) m) := by simp [hp.isSemiformula]
    exact nativeRead_sigma_skip hh (hπ i ((lt_add_one _).le.trans ha) hr)

end TruthLib.RigidityArithmeticUpper.SatBlock
