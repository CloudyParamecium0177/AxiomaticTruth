import TruthLib.EAPrefixEndpoints

/-! Local grammar equations for the internally bounded endpoint registry.
The input is still an arity oracle, not a raw bit-string lexer. -/
namespace TruthLib.EAPrefixEndpoints
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
variable (arity : V → V → V) (hA : LocallyDelta0Function₂ arity)

theorem endpoint_recur (s n : V) :
    endpoint arity hA s n =
      step (arity s n) n (endpoint arity hA s (n - 1)) (endpoint arity hA s) := by
  rw [endpoint_step]
  by_cases ha : arity s n = 0
  · simp [step, ha]
  by_cases hn : n = 0
  · simp [step, hn]
  have hnp : 0 < n := pos_iff_ne_zero.mpr hn
  rw [(construction arity hA).znth_table (pred_lt_self_of_pos hnp)]
  by_cases h1 : arity s n = 1
  · simp [step, hn, h1, endpoint]
  let u := endpoint arity hA s (n - 1)
  change step (arity s n) n u _ = step (arity s n) n u _
  by_cases hk : arity s n = 2 ∧ 1 < u ∧ u ≤ n
  · have hu : (2 : V) ≤ u := by
      rw [← one_add_one_eq_two]
      exact lt_iff_succ_le.mp hk.2.1
    have hr : u - 2 < n := (Arithmetic.tsub_lt_iff_left hu).mpr
      (hk.2.2.trans_lt (lt_of_lt_of_le (lt_add_one n) (by simp)))
    simpa [step, ha, hn, h1, hk, endpoint] using
      congrArg (fun z : V => min z n)
        ((construction arity hA).znth_table (v := fun _ => s) hr)
  · simp [step, ha, hn, h1, hk]

theorem endpoint_leaf {s n : V} (h : arity s n = 0) :
    endpoint arity hA s n = n + 1 := by
  rw [endpoint_recur]
  simp [step, h]

theorem endpoint_unary {s n : V} (h : arity s n = 1) (hn : 0 < n) :
    endpoint arity hA s n = endpoint arity hA s (n - 1) := by
  have hb : endpoint arity hA s (n - 1) ≤ n := by
    simpa [sub_add_self_of_le (pos_iff_one_le.mp hn)] using endpoint_le arity hA s (n - 1)
  rw [endpoint_recur]
  simp [step, h, hn.ne', min_eq_left hb]

theorem endpoint_binary {s n : V} (h : arity s n = 2)
    (hn : 0 < n) (hu : 1 < endpoint arity hA s (n - 1)) :
    endpoint arity hA s n =
      endpoint arity hA s (endpoint arity hA s (n - 1) - 2) := by
  let u := endpoint arity hA s (n - 1)
  have hb : u ≤ n := by
    simpa [u, sub_add_self_of_le (pos_iff_one_le.mp hn)] using endpoint_le arity hA s (n - 1)
  have hu0 : 1 < u := hu
  have hu' : (2 : V) ≤ u := by
    rw [← one_add_one_eq_two]
    exact lt_iff_succ_le.mp hu0
  have hr : u - 2 < n := (Arithmetic.tsub_lt_iff_left hu').mpr
      (hb.trans_lt (lt_of_lt_of_le (lt_add_one n) (by simp)))
  have hv : endpoint arity hA s (u - 2) ≤ n :=
    (endpoint_le arity hA s _).trans (lt_iff_succ_le.mp hr)
  rw [endpoint_recur]
  change step (arity s n) n u (endpoint arity hA s) = _
  simp [step, h, hn.ne', hu0, hb, min_eq_left hv]; rfl

end TruthLib.EAPrefixEndpoints
