import TruthLib.RigidityArithmeticUpperSatScheduleBlock
import TruthLib.RigidityArithmeticUpperSatTupleSplit
import TruthLib.RigidityArithmeticUpperPrefixMergeSuffix

/-! PA-internal reindexing laws for the unconsumed merge operands:
literal suffix composition, value slots, and exact block ordinal shift. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem takeLast_append_of_le (u v k : M) (hk : k ≤ len v) :
    takeLast (append u v) k = takeLast v k := by
  induction u using adjoin_ISigma1.sigma1_succ_induction
  · definability
  · simp
  case adjoin x u ih =>
    rw [append_cons,takeLast_adjoin,ite_eq_right,ih]
    exact not_lt_of_ge (hk.trans (by rw [append_len]; exact le_add_left le_rfl))

theorem suffix_split_at {v k : M} (hk : k ≤ len v) :
    ∃ u, len u = k ∧ v = append u (suffix v k) := by
  obtain ⟨u,w,hu,hw⟩ := append_split_at (w := v) hk
  have hlen : len v = k+len w := by rw [hw,append_len,hu]
  have hx : suffix v k = w := by
    unfold suffix
    rw [hlen,add_tsub_cancel_left]
    nth_rw 1 [hw]
    rw [takeLast_append_of_le u w (len w) le_rfl,takeLast_len_self]
  exact ⟨u,hu,hx.symm ▸ hw⟩

theorem suffix_nth_shift {v k i : M} (hk : k ≤ len v) :
    (suffix v k).[i] = v.[k+i] := by
  obtain ⟨u,hu,hw⟩ := suffix_split_at hk
  nth_rw 2 [hw]
  rw [←hu,append_nth_old]

theorem suffix_len (v k : M) : len (suffix v k) = len v-k :=
  len_takeLast (Arithmetic.sub_le_self _ _)

theorem suffix_comp {v k : M} (hk : k ≤ len v) (i : M) :
    suffix (suffix v k) i = suffix v (k+i) := by
  obtain ⟨u,hu,hw⟩ := suffix_split_at hk
  have hlen : len v = k+len (suffix v k) := by
    rw [suffix_len]
    rw [add_comm,tsub_add_cancel_of_le hk]
  have hidx : len v-(k+i) = len (suffix v k)-i := by
    nth_rw 1 [hlen]
    exact add_tsub_add_eq_tsub_left _ _ _
  change takeLast (suffix v k) (len (suffix v k)-i) = takeLast v (len v-(k+i))
  rw [hidx]
  conv_rhs => lhs; rw [hw]
  rw [takeLast_append_of_le _ _ _ (Arithmetic.sub_le_self _ _)]

theorem level_rest_shift {b v i : M} (hv : v ≠ 0) (hh : v.[0] = b) :
    level v (run b v+i) = level (rest b v) i+1 := by
  have hs := suffix_comp (run_bound b v) i
  have hB := blocks_rest_match hv hh
  have hL := suffix_blocks_le (rest b v) (len (rest b v)-i)
  have he : suffix v (run b v) = rest b v := rfl
  change blocks v - blocks (suffix v (run b v+i)) =
    blocks (rest b v) - blocks (suffix (rest b v) i)+1
  rw [←hs,he]
  apply Arithmetic.sub_remove_left
  rw [hB]
  change blocks (rest b v)+1 =
    (blocks (rest b v) - blocks (takeLast (rest b v) (len (rest b v)-i))+1) +
      blocks (takeLast (rest b v) (len (rest b v)-i))
  rw [add_right_comm,tsub_add_cancel_of_le hL]

end TruthLib.RigidityArithmeticUpper.SatBlock
