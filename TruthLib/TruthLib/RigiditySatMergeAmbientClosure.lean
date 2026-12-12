import TruthLib.RigidityArithmeticUpperPrefixSlots
import TruthLib.RigiditySatMatrixAmbientCloseCore

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic PAAxiomPrefixes InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem retainPrefixVec_left {k e i : M} (h : i<k) :
    (retainPrefixVec k e).[i] = ^#i := by
  rw [retainPrefixVec,append_nth_new _ _ _ (by simpa using h),nth_bvarVec _ _ _ h]
  simp

private theorem retainPrefixVec_right (k e j : M) (h : j < len e) :
    (retainPrefixVec k e).[k+j] = numeral e.[j] := by
  simpa only [retainPrefixVec,len_bvarVec] using
    (show (append (bvarVec 0 k) (numeralVector e)).[len (bvarVec 0 k)+j] = numeral e.[j] from
      (append_nth_old _ _ _).trans (numeralVector_nth h))

theorem mergeEmbedding_retainPrefix_commute {o off old : M}
    (cover : ∀ j < old, ∃ t < len o, slot o.[t] = off+j) (k e : M) :
    termSubstVec ℒₒᵣ (old+(k+len e)) (retainPrefixVec (len o+k) e)
      (embeddingVector o off old (old+(k+len e))) =
    termSubstVec ℒₒᵣ (old+(k+len e)) (embeddingVector o off old (old+k))
      (retainPrefixVec (old+k) e) := by
  have hL := (embeddingVector_wellFormed (n:=k+len e) cover).isUTerm
  have hR : IsUTermVec ℒₒᵣ (old+(k+len e)) (retainPrefixVec (old+k) e) := by
    simpa only [add_assoc] using (retainPrefixVec_wf (old+k) e).isUTerm
  apply nth_ext' (old+(k+len e)) (len_termSubstVec hL) (len_termSubstVec hR)
  intro i hi
  rw [nth_termSubstVec hL hi,nth_termSubstVec hR hi,embeddingVector_nth _ _ _ _ _ hi,
    termSubst_bvar]
  by_cases hb : i < old+k
  · rw [retainPrefixVec_left hb,termSubst_bvar,embeddingVector_nth _ _ _ _ _ hb]
    apply retainPrefixVec_left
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
    rw [hidx,retainPrefixVec_right _ _ _ he]
    conv_rhs => arg 3; arg 2; rw [hi']
    rw [retainPrefixVec_right _ _ _ he,numeral_substs (embeddingVector_wellFormed (n:=k) cover)]

theorem closeMatrixAmbient_mergeChild {o off old k e p : M}
    (cover : ∀ j < old, ∃ t < len o, slot o.[t] = off+j)
    (hp : IsSemiformula ℒₒᵣ (old+(k+len e)) p) :
    closeMatrixAmbient (len o+k) e
        (subst ℒₒᵣ (embeddingVector o off old (old+(k+len e))) p) =
      subst ℒₒᵣ (embeddingVector o off old (old+k)) (closeMatrixAmbient (old+k) e p) := by
  have h₁ := embeddingVector_wellFormed (n:=k+len e) cover
  have h₂ := embeddingVector_wellFormed (n:=k) cover
  have hL : IsSemitermVec ℒₒᵣ (len o+(k+len e)) (len o+k) (retainPrefixVec (len o+k) e) := by
    simpa only [add_assoc] using retainPrefixVec_wf (len o+k) e
  have hR : IsSemitermVec ℒₒᵣ (old+(k+len e)) (old+k) (retainPrefixVec (old+k) e) := by
    simpa only [add_assoc] using retainPrefixVec_wf (old+k) e
  unfold closeMatrixAmbient
  rw [substs_substs hp hL h₁,substs_substs hp h₂ hR,mergeEmbedding_retainPrefix_commute cover k e]

#print axioms mergeEmbedding_retainPrefix_commute
#print axioms closeMatrixAmbient_mergeChild
end TruthLib.RigidityArithmeticUpper.SatBlock
