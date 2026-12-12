import TruthLib.EATypedFormulaTemplates
import TruthLib.EAFormulaTemplateTable

/-! A locally bounded-arithmetic correspondence of parsed logical rows
transports the *literal* compiler output. No preservation of term syntax,
binder names, intervals, token counts or widths is required. -/
namespace TruthLib.EAFGShapeTransport
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EATypedPrefix EATypedFormulaTemplates EAFormulaTemplates
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- The relation need not be a bijection or even a function; it may
ignore all term rows. It only describes the displayed logical children. -/
structure ShapeRelation (s t bound : V) (R : V → V → Prop) : Prop where
  localRows : LocallyDelta0 (fun w : Fin 2 → V => R (w 1) (w 0))
  targetBound : ∀ {i j}, R i j → j < bound
  sourceSort : ∀ {i j}, R i j → sort s i = 2
  targetSort : ∀ {i j}, R i j → sort t j = 2
  sameHead : ∀ {i j}, R i j → logicalTag s i = logicalTag t j
  leftRows : ∀ {i j}, R i j → logicalTag s i ≠ 0 → R (left s i) (left t j)
  rightRows : ∀ {i j}, R i j → (logicalTag s i = 2 ∨ logicalTag s i = 3) →
    R (right s i) (right t j)

private theorem G_step (p : Templates V) {s t i j b : V} {R : V → V → Prop}
    (h : ShapeRelation s t b R) (hij : R i j)
    (ih : ∀ k < i, ∀ l, R k l → F p skeleton s k = F p skeleton t l) :
    G p skeleton s i = G p skeleton t j := by
  have heads := h.sameHead hij
  change emitG p (logicalTag s i) (F p skeleton s (left s i)) (F p skeleton s (right s i)) =
    emitG p (logicalTag t j) (F p skeleton t (left t j)) (F p skeleton t (right t j))
  rw [← heads]
  rcases good_of_sort (h.sourceSort hij) with hl | hu | hb
  · have hz : logicalTag s i = 0 := hl.1
    simp [hz,emitG]
  · obtain ⟨ht,ld,_⟩ := hu
    change logicalTag s i = 1 ∨ logicalTag s i = 4 ∨ logicalTag s i = 5 at ht
    change left s i < i at ld
    have hn : logicalTag s i ≠ 0 := by rcases ht with t0 | t0 | t0 <;> rw [t0] <;> simp
    have el := ih _ ld _ (h.leftRows hij hn)
    rcases ht with ht | ht | ht <;> simp [emitG,ht,el]
  · obtain ⟨ht,ld,rd,_⟩ := hb
    change logicalTag s i = 2 ∨ logicalTag s i = 3 at ht
    change left s i < i at ld
    change right s i < i at rd
    have hn : logicalTag s i ≠ 0 := by rcases ht with t0 | t0 <;> rw [t0] <;> simp
    have el := ih _ ld _ (h.leftRows hij hn)
    have er := ih _ rd _ (h.rightRows hij ht)
    rcases ht with ht | ht <;> simp [emitG,ht,el,er]

/-- True at arbitrary internal nodes and lengths using only bounded
arithmetic induction on row index (no truth predicate in that induction). -/
theorem transport (p : Templates V) {s t b : V} {R : V → V → Prop}
    (h : ShapeRelation s t b R) {i j : V} (hij : R i j) :
    F p skeleton s i = F p skeleton t j ∧ G p skeleton s i = G p skeleton t j := by
  let P (i : V) := ∀ j < b, R i j → F p skeleton s i = F p skeleton t j
  have hp : LocallyDelta0Pred P := by
    let a := LocallyDelta0Function.var (V := V) (1 : Fin 2)
    let z := LocallyDelta0Function.var (V := V) (0 : Fin 2)
    have he := LocallyDelta0.eq ((F_locallyDelta0 p skeleton s).comp₁ a)
      ((F_locallyDelta0 p skeleton t).comp₁ z)
    exact LocallyDelta0.ball_lt_function (LocallyDelta0Function.const b) (h.localRows.imp he)
  have allRows : ∀ i, P i := by
    apply LocallyDelta0Pred.order_induction hp
    intro i ih j _ hij
    rw [F_G_typed _ (h.sourceSort hij), F_G_typed _ (h.targetSort hij)]
    exact congrArg _ (G_step p h hij (fun k hk l hkl => ih k hk l (h.targetBound hkl) hkl))
  exact ⟨allRows i j (h.targetBound hij) hij,
    G_step p h hij (fun k _ l hkl => allRows k l (h.targetBound hkl) hkl)⟩

end TruthLib.EAFGShapeTransport
