import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.EA.HFS.CourseOfValues
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.EA.HFS.Vec

/-! Endpoint registry for already tokenized prefix trees. Offsets count from
the right; return zero for failure and endpoint + 1 for success. -/
namespace TruthLib.EAPrefixEndpoints
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def step (a n u : V) (read : V → V) : V :=
  if a = 0 then n + 1 else
  if n = 0 then 0 else
  if a = 1 then min u n else
  if a = 2 ∧ 1 < u ∧ u ≤ n then min (read (u - 2)) n else 0

theorem step_le (a n u : V) (read : V → V) : step a n u read ≤ n + 1 := by
  unfold step
  split
  · exact le_rfl
  · split
    · exact zero_le
    · split
      · exact (min_le_right _ _).trans (le_of_lt (lt_add_one _))
      · split
        · exact (min_le_right _ _).trans (le_of_lt (lt_add_one _))
        · exact zero_le

variable (arity : V → V → V)
variable (hA : LocallyDelta0Function₂ arity)

noncomputable def construction : CourseOfValues.Construction V 1 where
  val v n T := step (arity (v 0) n) n (znth T (n - 1)) (znth T)
  val_locallyDelta0 := by
    let p (i : Fin 3) := LocallyDelta0Function.var (V := V) i
    have ha := hA.comp₂ (p 2) (p 1)
    have hu := LocallyDelta0Function.znth.comp₂ (p 0)
      (LocallyDelta0Function.sub.comp₂ (p 1) (LocallyDelta0Function.const 1))
    have hr := LocallyDelta0Function.znth.comp₂ (p 0)
      (LocallyDelta0Function.sub.comp₂ hu (LocallyDelta0Function.const 2))
    simpa [step, p] using
      LocallyDelta0Function.ite (LocallyDelta0.eq ha (LocallyDelta0Function.const 0))
        (LocallyDelta0Function.add_one (p 1)) <|
      LocallyDelta0Function.ite (LocallyDelta0.eq (p 1) (LocallyDelta0Function.const 0))
        (LocallyDelta0Function.const 0) <|
      LocallyDelta0Function.ite (LocallyDelta0.eq ha (LocallyDelta0Function.const 1))
        (LocallyDelta0Function.min.comp₂ hu (p 1)) <|
      LocallyDelta0Function.ite
        ((LocallyDelta0.eq ha (LocallyDelta0Function.const 2)).and
          ((LocallyDelta0.lt (LocallyDelta0Function.const 1) hu).and
            (LocallyDelta0.le hu (p 1))))
        (LocallyDelta0Function.min.comp₂ hr (p 1)) (LocallyDelta0Function.const 0)
  bound _ n := n + 1
  bound_monotone := by
    intro v m n h
    exact add_le_add_left h 1
  bound_locallyDelta0 := LocallyDelta0Function.add_one (LocallyDelta0Function.var 0)

noncomputable def endpoint (s n : V) : V :=
  (construction arity hA).result (fun _ => s) n

theorem endpoint_le (s n : V) : endpoint arity hA s n ≤ n + 1 :=
  (construction arity hA).result_le_bound n

theorem endpoint_step (s n : V) :
    let c := construction arity hA
    endpoint arity hA s n =
      step (arity s n) n (znth (c.table (fun _ => s) n) (n - 1))
        (znth (c.table (fun _ => s) n)) := by
  apply CourseOfValues.Construction.result_eq_val
  exact step_le _ _ _ _

/-- An entire registry of internally many rows exists in the same EA model. -/
theorem table_correct (s m : V) :
    ∃ t : V, Seq t ∧ lh t = m ∧ ∀ i < m, znth t i = endpoint arity hA s i := by
  let c := construction arity hA
  exact ⟨c.table (fun _ => s) m, (c.table_seq m).1, (c.table_seq m).2,
    fun _ hi => c.znth_table hi⟩
end TruthLib.EAPrefixEndpoints
