import TruthLib.EATermValues

/-! Turn fixed arithmetic code for one evaluation step into a fixed
arithmetic graph for a whole internally finite term evaluation. This is a
graph compiler, not a use of a model-dependent locally definable formula
as an object-language sentence. -/
namespace TruthLib.EATermValues
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA

/-- Arguments of the input graph: value, source, environment, input bound,
row, preceding-values table. Output graph: value, source, environment,
input bound, row. -/
def termValueGraph (g : ArithmeticSemisentence 6) : ArithmeticSemisentence 5 :=
  “y s e b i. ∃ t, !seqDef t ∧ !lhDef (i + 1) t ∧ !znthDef y t i ∧
    ∀ j < i + 1, ∃ u, !znthDef u t j ∧ !g u s e b j t”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- The fixed graph evaluates to the uniquely computed EA value. -/
theorem termValueGraph_spec (ops : Rows V) (g : ArithmeticSemisentence 6)
    (h : ∀ v : Fin 6 → V, (V ⊧/v g) ↔
      v 0 = evalStep ops (v 1) (v 2) (v 3) (v 4) (znth (v 5)))
    (v : Fin 5 → V) : (V ⊧/v (termValueGraph g)) ↔
      v 0 = value ops (v 1) (v 2) (v 3) (v 4) := by
  have he : (V ⊧/v (termValueGraph g)) ↔
      ∃ t : V, Seq t ∧ lh t = v 4 + 1 ∧ znth t (v 4) = v 0 ∧
        ∀ j < v 4+1, znth t j = evalStep ops (v 1) (v 2) (v 3) j (znth t) := by
    simp [termValueGraph, EA.seq_defined.iff, EA.lh_defined.iff,
      EA.znth_defined.iff, h, eq_comm]
  rw [he]
  constructor
  · rintro ⟨t, _, _, hval, hrows⟩
    exact hval.symm.trans (value_table_unique ops _ _ _ _ t hrows _ (lt_add_one _))
  · intro hval
    obtain ⟨t, ht, hl, hh⟩ := value_table_equations ops (v 1) (v 2) (v 3) (v 4+1)
    have hs : ∀ i < v 4+1, znth t i = evalStep ops (v 1) (v 2) (v 3) i (znth t) :=
      fun i hi => (hh i hi).2.1
    refine ⟨t, ht, hl, ?_, hs⟩
    exact (value_table_unique ops _ _ _ _ t hs _ (lt_add_one _)).trans hval.symm


/-- Converts callback graphs into an arithmetic step graph over the unchanged
arithmetic language. -/
def termStepGraph (tagG leftG rightG : ArithmeticSemisentence 3)
    (leafG : ArithmeticSemisentence 4) : ArithmeticSemisentence 6 :=
  “y s e b i t. ∃ op l r z x w,
    !tagG op s i ∧ !leftG l s i ∧ !rightG r s i ∧ !leafG z s e i ∧
    ((l < i ∧ !znthDef x t l) ∨ (i ≤ l ∧ x = 0)) ∧
    ((r < i ∧ !znthDef w t r) ∨ (i ≤ r ∧ w = 0)) ∧
    (op = 0 → y = 0) ∧
    (op = 1 → ((z ≤ b ∧ y = z) ∨ (b ≤ z ∧ y = b))) ∧
    (op = 2 → y = x + 1) ∧
    (op = 3 → y = x + w) ∧
    (op = 4 → y = x * w) ∧
    (op ≠ 0 ∧ op ≠ 1 ∧ op ≠ 2 ∧ op ≠ 3 ∧ op ≠ 4 → y = 0)”

private theorem read_iff (i j t x : V) :
    ((j < i ∧ x = znth t j) ∨ (i ≤ j ∧ x = 0)) ↔
      x = (if j < i then znth t j else 0) := by
  by_cases h : j < i
  · simp [h,h.not_ge]
  · simp [h,le_of_not_gt h]

private theorem min_iff (x z b : V) :
    ((z ≤ b ∧ x = z) ∨ (b ≤ z ∧ x = b)) ↔ x = min b z := by
  constructor
  · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩)
    · rw [min_eq_right h]
    · rw [min_eq_left h]
  · intro hx
    rcases le_total z b with h | h
    · exact .inl ⟨h, by rwa [min_eq_right h] at hx⟩
    · exact .inr ⟨h, by rwa [min_eq_left h] at hx⟩

private theorem branches_iff (op y b z x w : V) :
    ((op = 0 → y = 0) ∧ (op = 1 → y = min b z) ∧
      (op = 2 → y = x+1) ∧ (op = 3 → y = x+w) ∧ (op = 4 → y = x*w) ∧
      (op ≠ 0 ∧ op ≠ 1 ∧ op ≠ 2 ∧ op ≠ 3 ∧ op ≠ 4 → y = 0)) ↔
    y = (if op = 0 then 0 else if op = 1 then min b z else
      if op = 2 then x+1 else if op = 3 then x+w else if op = 4 then x*w else 0) := by
  by_cases h0 : op = 0
  · subst op; simp
  by_cases h1 : op = 1
  · subst op; simp
  by_cases h2 : op = 2
  · subst op; simp
  by_cases h3 : op = 3
  · subst op; simp
  by_cases h4 : op = 4
  · subst op; simp
  · simp [h0,h1,h2,h3,h4]

theorem termStepGraph_spec (ops : Rows V) (tagG leftG rightG : ArithmeticSemisentence 3)
    (leafG : ArithmeticSemisentence 4)
    (ht : ∀ v : Fin 3 → V, (V ⊧/v tagG) ↔ v 0 = ops.tag (v 1) (v 2))
    (hl : ∀ v : Fin 3 → V, (V ⊧/v leftG) ↔ v 0 = ops.left (v 1) (v 2))
    (hr : ∀ v : Fin 3 → V, (V ⊧/v rightG) ↔ v 0 = ops.right (v 1) (v 2))
    (hf : ∀ v : Fin 4 → V, (V ⊧/v leafG) ↔ v 0 = ops.leaf (v 1) (v 2) (v 3))
    (v : Fin 6 → V) : (V ⊧/v (termStepGraph tagG leftG rightG leafG)) ↔
      v 0 = evalStep ops (v 1) (v 2) (v 3) (v 4) (znth (v 5)) := by
  simp [termStepGraph, ht, hl, hr, hf, EA.znth_defined.iff,
    read_iff, min_iff, evalStep, readEarlier]
  let tag := ops.tag (v 1) (v 4)
  by_cases h0 : tag = 0
  · simp [tag] at h0
    simp [h0]
  by_cases h1 : tag = 1
  · simp [tag] at h1
    simp [h1]
  by_cases h2 : tag = 2
  · simp [tag] at h2
    simp [h2]
  by_cases h3 : tag = 3
  · simp [tag] at h3
    simp [h3]
  by_cases h4 : tag = 4
  · simp [tag] at h4
    simp [h4]
  · simp [tag] at h0 h1 h2 h3 h4
    simp [h0,h1,h2,h3,h4]

end TruthLib.EATermValues
