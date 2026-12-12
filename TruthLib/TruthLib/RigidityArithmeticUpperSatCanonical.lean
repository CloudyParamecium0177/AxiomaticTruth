import TruthLib.RigidityArithmeticUpperSatMatrixTransport

/-! Removing the actual dummy existential of the Σ canonicalizer in
the literal Cut reader. This checks the native right-matrix capture
map, not just the rank or semantic vacuity of an abstract dummy. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem schedule_dummy_right_slot (v i : M) (hi : i < len v) :
    slot (schedule (dummy M) v).[i+1] = 1+i := by
  have hi' : i+1 < len (dummy M)+len v := by simpa [add_comm] using add_lt_add_right hi 1
  have hle : i+1 ≤ 1+len v := by simpa only [dummy_len] using hi'.le
  have hh := stage_dummy_left v (i+1) le_add_self hle
  have hcons := (stage_consumption (dummy M) v (i+1) hi'.le).2.2.1
  have hr : right (stage (dummy M) v (i+1)) = i := by
    rw [hh,add_comm 1] at hcons
    exact add_right_cancel hcons
  rcases stage_next (dummy M) v (i+1) hi' with ⟨hh',_,_,_⟩ | ⟨_,_,_,he⟩
  · simp only [hh,dummy_len,_root_.lt_irrefl] at hh'
  · rw [he,slot_entry,hr,dummy_len]

theorem dummy_image (v i : M) :
    image (schedule (dummy M) v) 1 (len v) i = if i < len v then i else i+1 := by
  by_cases hi : i < len v
  · let j := len v-(i+1)
    have hji : j+1 = len v-i := by simpa [j] using (Arithmetic.sub_succ_add_succ hi (0:M))
    have hj : j < len v := (lt_add_one _).trans_le (hji.trans_le (Arithmetic.sub_le_self _ _))
    have hindex : j+1 < len (schedule (dummy M) v) := by
      simpa [schedule_len,add_comm] using add_lt_add_right hj 1
    have hnode := schedule_dummy_right_slot v j hj
    have hpos := position_spec _ _ ⟨j+1,hindex,hnode⟩
    have hloc := schedule_slot_injective hpos.1 hindex (hpos.2.trans hnode.symm)
    simp only [image,hi,ite_true]
    change len (schedule (dummy M) v) - (position (schedule (dummy M) v) (1+j)+1) = i
    rw [hloc,schedule_len,dummy_len]
    apply Arithmetic.sub_remove_left
    have hsum : len v = i + (j+1) := by
      rw [hji,add_comm,tsub_add_cancel_of_le hi.le]
    rw [hsum]
    ac_rfl
  · have h := tsub_add_cancel_of_le (le_of_not_gt hi)
    simp only [image,hi,ite_false,schedule_len,dummy_len]
    rw [show (1+len v)+(i-len v) = 1+((i-len v)+len v) by ac_rfl,h,add_comm]

theorem dummy_term_environment (v u e x : M) (hu : len u = len v) :
    let vec := embeddingVector (schedule (dummy M) v) 1 (len v) (len v+len e)
    termValVec (append u (x ∷ e)) (len v+len e) vec = append u e := by
  let vec := embeddingVector (schedule (dummy M) v) 1 (len v) (len v+len e)
  have hv : IsSemitermVec ℒₒᵣ (len v+len e) (len (dummy M)+len v+len e) vec := by
    simpa only [vec,dummy_len] using rightMatrix_slots (dummy M) v (len e)
  change termValVec (append u (x ∷ e)) (len v+len e) vec = append u e
  apply nth_ext' (len v+len e) (len_termValVec hv.isUTerm) (by simp [append_len,hu])
  intro i hi
  rw [nth_termValVec hv.isUTerm hi]
  change termVal (append u (x ∷ e)) vec.[i] = _
  rw [embeddingVector_nth _ _ _ _ _ hi, dummy_image, termVal_bvar]
  by_cases ht : i < len v
  · rw [ite_eq_left ht,append_nth_new _ _ _ (hu.symm ▸ ht),append_nth_new _ _ _ (hu.symm ▸ ht)]
  · rw [ite_eq_right ht]
    have he : i = len u+(i-len v) := by rw [hu,add_comm,tsub_add_cancel_of_le (le_of_not_gt ht)]
    have hes : i+1 = len u+((i-len v)+1) := by rw [←add_assoc,←he]
    rw [hes,append_nth_old,nth_adjoin_succ]
    conv_rhs => rw [he, append_nth_old]

theorem canon_matAgree {v e p x : M} (hp : IsSemiformula ℒₒᵣ (len v+len e) p)
    (hb : IsBounded p) :
    MatrixAgree v (x ∷ e) e (π₂ (canon (len e) (⟪v,p⟫ : M))) p := by
  intro u hu
  simp only [canon,canonData,pi₁_pair,pi₂_pair,joinData]
  change BoundedSatisfied (append u (x ∷ e)) (leftBody (dummy M) v (len e) (^⊤) ^⋏
      rightBody (dummy M) v (len e) p) ↔ BoundedSatisfied (append u e) p
  simp only [leftBody,substs_verum,BoundedSatisfied.and_iff,show BoundedSatisfied (append u (x ∷ e)) (^⊤) by simp,
    true_and]
  have hh := rightMatrix_disquotation (dummy M) v (len e) (append u (x ∷ e)) p hp hb
  dsimp only at hh
  rw [rightBody,hh]
  simpa only [dummy_len] using iff_of_eq (congrArg (fun r : M => BoundedSatisfied r p)
    (dummy_term_environment v u e x hu))

variable (U : Theory CutLanguage.L) [U.Δ₁] [𝗘𝗤 CutLanguage.L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
variable (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "Sr" => sigmaRun U ι hι ind oracle
local notation "Pr" => piRun U ι hι ind oracle

include ax hDiag in
theorem sigmaRun_canon_pi (a : M) (v e p : D) :
    letI := Ar
    letI := Pm
    IsSemiformula ℒₒᵣ (len v+len e) p → IsBounded p → (v=0 ∨ v.[0]=1) →
    let c := canon (len e) (⟪v,p⟫ : D)
    (Sr (a+1) (π₁ c) e (π₂ c) ↔ Pr a v e p) := by
  letI := Ar
  letI := Pm
  intro hp hb hpref c
  have hpre : π₁ c = 0 ∷ v := by simp [c,canon,canonData,joinData,tags_schedule_dummy]
  have hphase : run (0:D) v = 0 ∧ rest (0:D) v = v := by
    rcases hpref with h | h
    · simp [h]
    · have hn : v.[0] ≠ 0 := by simp [h]
      exact ⟨run_zero_mismatch hn,rest_of_mismatch hn⟩
  rw [hpre,sigmaRun_exists_cons U ax ι hι ind oracle hU hA h0 hDiag]
  have hg (x : D) : Sr (a+1) v (x ∷ e) (π₂ c) ↔ Pr a v e p := by
    rw [sigmaRun_actual U ax ι hι ind oracle hU hA h0 hDiag,hphase.1,hphase.2]
    have ht := (run_transport_matrix U ax ι hι ind oracle hU hA h0 hDiag a
      v (x ∷ e) e (π₂ c) p (canon_matAgree hp hb)).2
    simpa [len_zero_iff_eq_nil] using ht
  simp only [hg,exists_const]

end TruthLib.RigidityArithmeticUpper.SatBlock
