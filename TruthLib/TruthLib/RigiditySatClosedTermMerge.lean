import TruthLib.RigidityArithmeticUpperPrefixSlots
import TruthLib.RigiditySatClosedTermAmbientCore

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic PAAxiomPrefixes InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem retainClosedVec_left {k e i : M} (h : i<k) :
    (retainClosedVec k e).[i] = ^#i := by
  rw [retainClosedVec,append_nth_new _ _ _ (by simpa using h),nth_bvarVec _ _ _ h]
  simp

private theorem retainClosedVec_right (k e j : M) :
    (retainClosedVec k e).[k+j] = e.[j] := by
  simpa only [retainClosedVec,len_bvarVec] using
    (show (append (bvarVec 0 k) e).[len (bvarVec 0 k)+j] = e.[j] from
      (append_nth_old _ _ _))

theorem mergeEmbedding_retainClosed_commute {o off old : M}
    (cover : ∀ j < old, ∃ t < len o, slot o.[t] = off+j) (k e : M) (hc : ClosedTerms e) :
    termSubstVec ℒₒᵣ (old+(k+len e)) (retainClosedVec (len o+k) e)
      (embeddingVector o off old (old+(k+len e))) =
    termSubstVec ℒₒᵣ (old+(k+len e)) (embeddingVector o off old (old+k))
      (retainClosedVec (old+k) e) := by
  have hL := (embeddingVector_wellFormed (n:=k+len e) cover).isUTerm
  have hR : IsUTermVec ℒₒᵣ (old+(k+len e)) (retainClosedVec (old+k) e) := by
    simpa only [add_assoc] using (retainClosedVec_wf (old+k) e hc).isUTerm
  apply nth_ext' (old+(k+len e)) (len_termSubstVec hL) (len_termSubstVec hR)
  intro i hi
  rw [nth_termSubstVec hL hi,nth_termSubstVec hR hi,embeddingVector_nth _ _ _ _ _ hi,
    termSubst_bvar]
  by_cases hb : i < old+k
  · rw [retainClosedVec_left hb,termSubst_bvar,embeddingVector_nth _ _ _ _ _ hb]
    apply retainClosedVec_left
    have h := (embeddingVector_wellFormed (n:=k) cover).nth hb
    rwa [embeddingVector_nth _ _ _ _ _ hb,IsSemiterm.bvar] at h
  · have hle : old+k ≤ i := le_of_not_gt hb
    let j := i-(old+k)
    have he : j < len e := (tsub_lt_iff_left hle).mpr (by rwa [add_assoc])
    have hi' : i = old+k+j := by
      dsimp [j]
      rw [add_tsub_cancel_of_le hle]
    have ho : old ≤ i := le_trans le_self_add hle
    have hidx : image o off old i = len o+k+j := by
      rw [image_ambient_slot ho,hi',add_assoc old k j,add_tsub_cancel_left]
      ac_rfl
    rw [hidx,retainClosedVec_right _ _ _]
    conv_rhs => arg 3; arg 2; rw [hi']
    rw [retainClosedVec_right _ _ _,termSubst_zero (hc.nth he)]

theorem closeMatrixTerms_mergeChild {o off old k e p : M}
    (cover : ∀ j < old, ∃ t < len o, slot o.[t] = off+j)
    (hc : ClosedTerms e) (hp : IsSemiformula ℒₒᵣ (old+(k+len e)) p) :
    closeMatrixTerms (len o+k) e
        (subst ℒₒᵣ (embeddingVector o off old (old+(k+len e))) p) =
      subst ℒₒᵣ (embeddingVector o off old (old+k)) (closeMatrixTerms (old+k) e p) := by
  have h₁ := embeddingVector_wellFormed (n:=k+len e) cover
  have h₂ := embeddingVector_wellFormed (n:=k) cover
  have hL : IsSemitermVec ℒₒᵣ (len o+(k+len e)) (len o+k) (retainClosedVec (len o+k) e) := by
    simpa only [add_assoc] using retainClosedVec_wf (len o+k) e hc
  have hR : IsSemitermVec ℒₒᵣ (old+(k+len e)) (old+k) (retainClosedVec (old+k) e) := by
    simpa only [add_assoc] using retainClosedVec_wf (old+k) e hc
  unfold closeMatrixTerms
  rw [substs_substs hp hL h₁,substs_substs hp h₂ hR,mergeEmbedding_retainClosed_commute cover k e hc]

#print axioms mergeEmbedding_retainClosed_commute
#print axioms closeMatrixTerms_mergeChild
end TruthLib.RigidityArithmeticUpper.SatBlock
