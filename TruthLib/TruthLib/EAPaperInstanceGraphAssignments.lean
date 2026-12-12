import TruthLib.EAPaperInstanceGraphClosing
/-! Canonical exact-domain assignments for the two quantifier clauses. -/
namespace TruthLib.EAPaperInstanceGraphAssignments
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EATypedPrefix EACanonicalRank EAPaperInstanceGraphClosing EAFieldLexer
open scoped Classical
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def Canonical (m limit a : V) : Prop := EA.Seq a ∧ EA.lh a=rankBefore m limit
noncomputable def lookup (m a x : V) : V := znth a (rankBefore m x)

private noncomputable def updatedLookup (p a x b y : V) : V :=
  if y=x then b else lookup p a y

private noncomputable def denseMaker (p a x b : V) : CourseOfValues.Construction V 0 where
  val _ i _ := updatedLookup p a x b i
  bound _ _ := a+b
  val_locallyDelta0 := LocallyDelta0Function.ite (LocallyDelta0.eq (.var 1) (.const x))
    (.const b) (LocallyDelta0Function.znth.comp₂ (.const a) (rankBefore_local.comp₂ (.const p) (.var 1)))
  bound_locallyDelta0 := .const _
  bound_monotone := fun _ _ _ _ => le_rfl

private theorem dense_update (p a x b limit : V) :
    ∃ d : V, ∀ i<limit, znth d i=updatedLookup p a x b i := by
  let c := denseMaker p a x b
  refine ⟨c.table ![] limit,?_⟩
  intro i hi
  have hb : updatedLookup p a x b i ≤ a+b := by
    unfold updatedLookup lookup
    split
    · exact le_add_self
    · exact (EA.znth_le ..).trans le_self_add
  exact (c.znth_table hi).trans (c.result_eq_val hb)

def Update (p q limit a x b a' : V) : Prop :=
  Canonical q limit a' ∧ ∀ y<limit, y∈q →
    lookup q a' y=if y=x then b else lookup p a y

theorem update_unique (p q limit a x b : V) : ∃! a', Update p q limit a x b a' := by
  obtain ⟨dense,hd⟩ := dense_update p a x b limit
  obtain ⟨res,⟨hs,hl,hr⟩,unique⟩ := restrict_assignment q limit dense
  refine ⟨res,⟨⟨hs,hl⟩,fun i hi hm => (hr i hi hm).trans (hd i hi)⟩,?_⟩
  intro other h
  exact unique other ⟨h.1.1,h.1.2,fun i hi hm => (h.2 i hi hm).trans (hd i hi).symm⟩

noncomputable def update (p q limit a x b : V) : V := Classical.choose (update_unique p q limit a x b).exists

theorem update_spec (p q limit a x b : V) : Update p q limit a x b (update p q limit a x b) :=
  Classical.choose_spec (update_unique p q limit a x b).exists

theorem update_eq_iff (p q limit a x b z : V) : Update p q limit a x b z ↔ z=update p q limit a x b :=
  ⟨fun hz => (update_unique p q limit a x b).unique hz (update_spec ..), fun h => h ▸ update_spec ..⟩

/-- In a vacuous binder, *the list codes themselves* are independent of
the added value. This is not just observational equality of their terms. -/
theorem update_vacuous {q x : V} (h : x∉q) (p limit a b b' : V) :
    update p q limit a x b = update p q limit a x b' := by
  apply (update_eq_iff ..).mp
  have hw := update_spec p q limit a x b
  refine ⟨hw.1,?_⟩
  intro y hy hq
  have hne : y≠x := fun eq => h (eq ▸ hq)
  simpa only [ite_eq_right hne] using hw.2 y hy hq

def updateGraph : ArithmeticSemisentence 7 :=
  “z p q lim a x b. !seqDef z ∧ (∃ n, !rankGraph n q lim ∧ !lhDef n z) ∧
    ∀ y < lim, !bitDef y q →
    ∃ i, ∃ v, ∃ j, ∃ u, !rankGraph i q y ∧ !znthDef v z i ∧
      !rankGraph j p y ∧ !znthDef u a j ∧ ((y=x ∧ v=b) ∨ (y≠x ∧ v=u))”

theorem updateGraph_exact (v : Fin 7 → V) :
    (V ⊧/v updateGraph) ↔ v 0=update (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  rw [←update_eq_iff]
  have hg (y b x l r : V) : ((y=x ∧ l=b) ∨ (y≠x ∧ l=r)) ↔ l=if y=x then b else r := by
    by_cases h : y=x <;> simp [h]
  simp [updateGraph,EA.seq_defined.iff,rankGraph_spec,EA.lh_defined.iff,EA.bit_defined.iff,
    EA.znth_defined.iff,Update,Canonical,lookup,hg,eq_comm,and_assoc]

/-- Exact domain deletion under a binder, even for repeated bound names. -/
theorem binder_mask {t i : V} (hi : 0<i) (ha : arity t i=1)
    (ht : tag t i=9 ∨ tag t i=10) (y : V) :
    y ∈ maskOf t i ↔ y ∈ maskOf t (left t i) ∧ name t i ≠ y := by
  rw [maskOf_iff,maskOf_iff,freeSlot_binder hi ha ht]

/-- The extension and restriction for an actual quantified node:
at its name the new value is used; every other free name keeps its
canonical parent slot, whose existence follows from binder_mask. -/
theorem binder_update {t i : V} (hi : 0<i) (ha : arity t i=1)
    (ht : tag t i=9 ∨ tag t i=10) (a b : V) :
    let p := maskOf t i
    let q := maskOf t (left t i)
    let a' := update p q (t+1) a (name t i) b
    Canonical q (t+1) a' ∧
      (∀ y, y∈q → (y=name t i → lookup q a' y=b) ∧
        (y≠name t i → y∈p ∧ lookup q a' y=lookup p a y)) := by
  dsimp only
  obtain ⟨hcan,hval⟩ := update_spec (maskOf t i) (maskOf t (left t i)) (t+1) a (name t i) b
  refine ⟨hcan,?_⟩
  intro y hy
  have hlt : y<t+1 := lt_succ_iff_le.mpr (freeSlot_le ((maskOf_iff ..).mp hy))
  have hv := hval y hlt hy
  constructor
  · intro h
    rwa [ite_eq_left h] at hv
  · intro h
    exact ⟨(binder_mask hi ha ht y).mpr ⟨hy,h.symm⟩,by rwa [ite_eq_right h] at hv⟩

end TruthLib.EAPaperInstanceGraphAssignments
