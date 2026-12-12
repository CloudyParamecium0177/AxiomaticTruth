import TruthLib.EAPrefixEndpoints
import TruthLib.EAStrings

/-! A total term-value registry in EA. The child indices point backwards in a
token registry; bad references or unknown tags yield zero. Nonstandard row
indices are handled by AlphaCentauri's bounded course-of-values construction,
whose bound here is the fixed-height exponential majorant in EAStrings. -/
namespace TruthLib.EATermValues
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

structure Rows (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] where
  tag : V → V → V
  left : V → V → V
  right : V → V → V
  leaf : V → V → V → V
  tag_def : LocallyDelta0Function₂ tag
  left_def : LocallyDelta0Function₂ left
  right_def : LocallyDelta0Function₂ right
  leaf_def : LocallyDelta0Function fun v : Fin 3 → V => leaf (v 0) (v 1) (v 2)

open TruthLib.EAStrings (valueBound)

theorem valueBound_mono (b : V) {i j : V} (h : i ≤ j) :
    valueBound b i ≤ valueBound b j := by
  unfold valueBound
  exact EA.exp_monotone_le.mpr (mul_le_mul_left (EA.exp_monotone_le.mpr h))

noncomputable def readEarlier (i j : V) (read : V → V) := if j < i then read j else 0

noncomputable def evalStep (ops : Rows V) (s env b i : V) (read : V → V) : V :=
  let x := readEarlier i (ops.left s i) read
  let y := readEarlier i (ops.right s i) read
  if ops.tag s i = 0 then 0
  else if ops.tag s i = 1 then min b (ops.leaf s env i)
  else if ops.tag s i = 2 then x+1
  else if ops.tag s i = 3 then x+y
  else if ops.tag s i = 4 then x*y
  else 0

private theorem evalStep_bound (ops : Rows V) (s env b i : V) (read : V → V)
    (hread : ∀ j < i, read j ≤ valueBound b i) :
    evalStep ops s env b i read ≤ valueBound b (i+1) := by
  have rb (j : V) : readEarlier i j read ≤ valueBound b i := by
    unfold readEarlier
    split
    · exact hread _ (by assumption)
    · exact zero_le
  obtain ⟨hs, ha, hm⟩ := TruthLib.EAStrings.valueBound_step
    (rb (ops.left s i)) (rb (ops.right s i))
  unfold evalStep
  split
  · exact zero_le
  split
  · exact (min_le_left _ _).trans
      ((TruthLib.EAStrings.input_lt_valueBound b).le.trans (valueBound_mono b zero_le))
  split
  · exact hs
  split
  · exact ha
  split
  · exact hm
  · exact zero_le

/-- Parameter vector is source table, assignment, then the bound on inputs. -/
noncomputable def construction (ops : Rows V) : CourseOfValues.Construction V 3 where
  val v i t := evalStep ops (v 0) (v 1) (v 2) i (znth t)
  val_locallyDelta0 := by
    let p (i : Fin 5) := LocallyDelta0Function.var (V := V) i
    have tag := ops.tag_def.comp₂ (p 2) (p 1)
    have left := ops.left_def.comp₂ (p 2) (p 1)
    have right := ops.right_def.comp₂ (p 2) (p 1)
    have leaf := LocallyDelta0Function.comp₃ (g := ops.leaf) ops.leaf_def (p 2) (p 3) (p 1)
    have vx := LocallyDelta0Function.ite (LocallyDelta0.lt left (p 1))
      (LocallyDelta0Function.znth.comp₂ (p 0) left) (LocallyDelta0Function.const 0)
    have vy := LocallyDelta0Function.ite (LocallyDelta0.lt right (p 1))
      (LocallyDelta0Function.znth.comp₂ (p 0) right) (LocallyDelta0Function.const 0)
    change LocallyDelta0Function fun w : Fin 5 → V => evalStep ops (w 2) (w 3) (w 4) (w 1) (znth (w 0))
    simpa only [evalStep, readEarlier] using
      LocallyDelta0Function.ite (LocallyDelta0.eq tag (LocallyDelta0Function.const 0))
        (LocallyDelta0Function.const 0) <|
      LocallyDelta0Function.ite (LocallyDelta0.eq tag (LocallyDelta0Function.const 1))
        (LocallyDelta0Function.min.comp₂ (p 4) leaf) <|
      LocallyDelta0Function.ite (LocallyDelta0.eq tag (LocallyDelta0Function.const 2))
        (LocallyDelta0Function.add_one vx) <|
      LocallyDelta0Function.ite (LocallyDelta0.eq tag (LocallyDelta0Function.const 3))
        (LocallyDelta0Function.add.comp₂ vx vy) <|
      LocallyDelta0Function.ite (LocallyDelta0.eq tag (LocallyDelta0Function.const 4))
        (LocallyDelta0Function.mul.comp₂ vx vy) (LocallyDelta0Function.const 0)
  bound v i := valueBound (v 2) (i+1)
  bound_monotone := by
    intro v _ _ h
    exact valueBound_mono _ (add_le_add_left h _)
  bound_locallyDelta0 := by
    simpa [valueBound] using
      LocallyDelta0Function.exp.comp₁
        (LocallyDelta0Function.mul.comp₂
          (LocallyDelta0Function.add_one (LocallyDelta0Function.var (V := V) (3 : Fin 4)))
          (LocallyDelta0Function.exp.comp₁
            (LocallyDelta0Function.add_one (LocallyDelta0Function.var (V := V) (0 : Fin 4)))))

noncomputable def value (ops : Rows V) (s env b i : V) : V :=
  (construction ops).result ![s,env,b] i

theorem value_le (ops : Rows V) (s env b i : V) :
    value ops s env b i ≤ valueBound b (i+1) :=
  (construction ops).result_le_bound i

theorem value_recur (ops : Rows V) (s env b i : V) :
    value ops s env b i = evalStep ops s env b i (value ops s env b) := by
  let c := construction ops
  have ge (j : V) (hj : j < i) :
      znth (c.table ![s,env,b] i) j ≤ valueBound b i := by
    rw [c.znth_table hj]
    exact (value_le ops s env b j).trans (valueBound_mono b (lt_iff_succ_le.mp hj))
  have exactVal : value ops s env b i =
      evalStep ops s env b i (znth (c.table ![s,env,b] i)) :=
    c.result_eq_val (evalStep_bound ops s env b i _ ge)
  rw [exactVal]
  have sx (j : V) : readEarlier i j (znth (c.table ![s,env,b] i)) =
      readEarlier i j (value ops s env b) := by
    by_cases hj : j < i
    · simpa only [readEarlier, ite_eq_left hj, value, c] using c.znth_table (v := ![s,env,b]) hj
    · simp [readEarlier,hj]
  simp only [evalStep, sx]

theorem value_table (ops : Rows V) (s env b m : V) :
    ∃ t : V, Seq t ∧ lh t = m ∧ ∀ i < m,
      znth t i = value ops s env b i ∧ znth t i ≤ valueBound b m := by
  let c := construction ops
  refine ⟨c.table ![s,env,b] m, (c.table_seq m).1, (c.table_seq m).2, ?_⟩
  intro i hi
  have hr := c.znth_table (v := ![s,env,b]) hi
  exact ⟨hr,hr.symm ▸ (value_le ops s env b i).trans
    (valueBound_mono b (lt_iff_succ_le.mp hi))⟩


theorem value_locallyDelta0 (ops : Rows V) :
    LocallyDelta0Function fun w : Fin 4 → V => value ops (w 0) (w 1) (w 2) (w 3) := by
  let c := construction ops
  have H := c.result_locallyDelta0.retraction (![3,0,1,2] : Fin 4 → Fin 4)
  change LocallyDelta0Function fun w : Fin 4 → V => c.result ![w 0,w 1,w 2] (w 3)
  convert H using 2
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  exact Fin.elim0 j

/-- Numerical constants, variables, and the three operations match the
original raw (unclipped) input semantics when the leaf bound is valid. -/
theorem value_zero (ops : Rows V) {s e b i : V} (h : ops.tag s i = 0) :
    value ops s e b i = 0 := by rw [value_recur]; simp [evalStep,h]

theorem value_leaf (ops : Rows V) {s e b i : V} (h : ops.tag s i = 1)
    (hb : ops.leaf s e i ≤ b) : value ops s e b i = ops.leaf s e i := by
  rw [value_recur]
  simp [evalStep,h,min_eq_right hb]

theorem value_succ (ops : Rows V) {s e b i : V} (h : ops.tag s i = 2)
    (hl : ops.left s i < i) : value ops s e b i = value ops s e b (ops.left s i)+1 := by
  rw [value_recur]
  simp [evalStep,readEarlier,h,hl]

theorem value_add (ops : Rows V) {s e b i : V} (h : ops.tag s i = 3)
    (hl : ops.left s i < i) (hr : ops.right s i < i) :
    value ops s e b i = value ops s e b (ops.left s i)+value ops s e b (ops.right s i) := by
  rw [value_recur]
  simp [evalStep,readEarlier,h,hl,hr]

theorem value_mul (ops : Rows V) {s e b i : V} (h : ops.tag s i = 4)
    (hl : ops.left s i < i) (hr : ops.right s i < i) :
    value ops s e b i = value ops s e b (ops.left s i)*value ops s e b (ops.right s i) := by
  rw [value_recur]
  simp [evalStep,readEarlier,h,hl,hr]

theorem value_table_equations (ops : Rows V) (s env b m : V) :
    ∃ t : V, Seq t ∧ lh t = m ∧ ∀ i < m,
      znth t i = value ops s env b i ∧
      znth t i = evalStep ops s env b i (znth t) ∧ znth t i ≤ valueBound b m := by
  obtain ⟨t,hs,hl,ht⟩ := value_table ops s env b m
  refine ⟨t,hs,hl,?_⟩
  intro i hi
  refine ⟨(ht i hi).1, ?_, (ht i hi).2⟩
  rw [(ht i hi).1, value_recur]
  have he (j : V) : readEarlier i j (value ops s env b) = readEarlier i j (znth t) := by
    by_cases hj : j < i
    · simpa only [readEarlier, ite_eq_left hj] using (ht j (hj.trans hi)).1.symm
    · simp [readEarlier,hj]
  simp only [evalStep, he]


/-- Fixed-height elementary bound on the *entire code* of the table,
not merely each entry. This is the course-of-values set representation;
there is no unbounded sequence-encoding assumption. -/
theorem value_table_elementary_code (ops : Rows V) (s env b m : V) :
    ∃ t < Exp.exp ⟪m, valueBound b (m+1)+1⟫, Seq t ∧ lh t = m ∧ ∀ i < m,
      znth t i = value ops s env b i := by
  let c := construction ops
  let v : Fin 3 → V := ![s,env,b]
  refine ⟨c.table v m, ?_, (c.table_seq m).1, (c.table_seq m).2, ?_⟩
  · exact c.recursion.result_lt_bound v m
  · intro i hi
    exact c.znth_table hi

/-- Any table obeying the same row equations agrees with the constructed
table at every row. The induction formula compares two already coded
arithmetic tables; it does not mention the recursion or truth. -/
theorem value_table_unique (ops : Rows V) (s env b m t : V)
    (he : ∀ i < m, znth t i = evalStep ops s env b i (znth t)) :
    ∀ i < m, znth t i = value ops s env b i := by
  obtain ⟨u, _, _, hu⟩ := value_table_equations ops s env b m
  let P (n : V) := ∀ i < n, i < m → znth t i = znth u i
  have hP : LocallyDelta0Pred P := by
    let f := LocallyDelta0Function.var (V := V) (0 : Fin 2)
    let g := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    have zt := LocallyDelta0Function.znth.comp₂ (LocallyDelta0Function.const t) f
    have zu := LocallyDelta0Function.znth.comp₂ (LocallyDelta0Function.const u) f
    exact (LocallyDelta0.ball_lt_function g
      ((LocallyDelta0.lt f (LocallyDelta0Function.const m)).imp
        (LocallyDelta0.eq zt zu))).of_iff (fun _ => Iff.rfl)
  have hall : ∀ n, P n := by
    apply LocallyDelta0Pred.succ_induction hP
    · intro i hi; simp at hi
    · intro n hn i hi him
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | rfl
      · exact hn i hlt him
      · rw [he i him, (hu i him).2.1]
        have hor (j : V) : readEarlier i j (znth t) = readEarlier i j (znth u) := by
          by_cases hj : j < i
          · simpa only [readEarlier, ite_eq_left hj] using hn j hj (hj.trans him)
          · simp [readEarlier,hj]
        simp only [evalStep,hor]
  exact fun i hi => (hall m i hi hi).trans (hu i hi).1

end TruthLib.EATermValues
