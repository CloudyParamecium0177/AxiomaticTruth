import TruthLib.RigidityArithmeticUpperPrefixMergedMatrix
import TruthLib.RigidityArithmeticUpperPrefixMergeAgreement

namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def suffix (v i : M) : M := takeLast v (len v-i)

@[simp] theorem suffix_zero (v : M) : suffix v 0 = v := by simp [suffix]
@[simp] theorem suffix_final (v : M) : suffix v (len v) = 0 := by simp [suffix]

theorem suffix_adjoin {v i : M} (hi : i < len v) :
    suffix v i = v.[i] ∷ suffix v (i+1) := by
  have hlen : len v - (i+1) + 1 = len v - i := by
    simpa using (Arithmetic.sub_succ_add_succ hi (0:M))
  have hlt : len v - (i+1) < len v :=
    lt_of_lt_of_le (lt_add_one _) (hlen ▸ Arithmetic.sub_le_self (len v) i)
  unfold suffix
  rw [← hlen, takeLast_succ_of_lt hlt,hlen]
  congr 2
  exact Arithmetic.sub_remove_left (Arithmetic.sub_spec_of_ge hi.le)

noncomputable def remaining (v p i : M) : M := wrap (suffix v i) p

@[simp] theorem remaining_zero (v p : M) : remaining v p 0 = wrap v p := by simp [remaining]
@[simp] theorem remaining_final (v p : M) : remaining v p (len v) = p := by simp [remaining]

theorem remaining_step {v p i : M} (hi : i < len v) :
    remaining v p i = if v.[i] = 0 then ^∃ (remaining v p (i+1)) else ^∀ (remaining v p (i+1)) := by
  unfold remaining
  rw [suffix_adjoin hi,wrap_adjoin]

theorem remaining_wellFormed {v p n i : M} (hi : i ≤ len v)
    (hp : IsSemiformula ℒₒᵣ (n+len v) p) :
    IsSemiformula ℒₒᵣ (n+i) (remaining v p i) := by
  apply (wrap_semiformula _ _ _).mpr
  unfold suffix
  simpa [len_takeLast (Arithmetic.sub_le_self (len v) i),add_assoc,
    add_comm i (len v-i),Arithmetic.sub_add_self_of_le hi] using hp

instance remaining.definable : 𝚺ᴬ₁-Function₃ (remaining : M → M → M → M) := by
  unfold remaining suffix
  definability

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
