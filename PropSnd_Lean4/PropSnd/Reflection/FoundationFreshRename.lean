import PropSnd.Reflection.InductionAxiom

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Witness PropSnd.Hilbert
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private lt_succT lt_addL lt_addR lt_mulL lt_mulR lt_negF lt_andL lt_andR lt_allQF
  from PropSnd.Hilbert.ClosedSubst
open private subFormulaTest from PropSnd.Arithmetic.Legality

private def noBinderStep : Program :=
  let d := Program.quot Program.k (Program.constant 4)
  let m := Program.modulo Program.k (Program.constant 4)
  let l := Program.entry Program.acc (.fst d)
  let r := Program.entry Program.acc (.snd d)
  .condEq m .zero .one <| .condEq m .one (.entry .acc d) <|
    .condEq m (Program.constant 2) (.condEq l .one r .zero) <|
      .condEq (.fst d) .par .zero r

private noncomputable def bit (x p : V) : V :=
  (Program.byCode noBinderStep (.snd .arg) (.fst .arg)).eval ⟪x,p⟫

/-- Arithmetic test for absence of a name from all binder positions,
separate from absence among free variables. -/
def NoBinder (x p : V) : Prop := bit x p = 1

instance : Language.DefinableRel ℒₒᵣ (NoBinder : V → V → Prop) := by
  unfold NoBinder bit
  arith_def

private theorem bit_unfold (x p : V) :
    bit x p = noBinderStep.eval ⟪p, ⟪Program.tab noBinderStep p x, x⟫⟫ := by
  simp [bit, Program.eval_below]

private theorem prev (x p q : V) (h : q < p) :
    nth (Program.tab noBinderStep p x) q = bit x q := by
  rw [Program.tab_entry _ _ _ _ h, bit_unfold]

@[simp] theorem noBinder_eqn (x l r : V) : NoBinder x (eqn l r) := by
  unfold NoBinder
  rw [bit_unfold]
  simp [noBinderStep, Program.k, Program.par, Program.acc, eqn]

@[simp] theorem noBinder_neg (x p : V) : NoBinder x (neg p) ↔ NoBinder x p := by
  unfold NoBinder
  rw [bit_unfold x (neg p)]
  have dm : neg p % 4 = (1 : V) := by simp [neg]
  have dd : neg p / 4 = p := by simpa [neg] using tag_div p 1 (by decide)
  simp [noBinderStep, Program.k, Program.par, Program.acc, dm, dd]
  change nth (Program.tab noBinderStep (neg p) x) p = 1 ↔ bit x p = 1
  rw [prev x _ _ (lt_negF p)]

@[simp] theorem noBinder_and (x p q : V) : NoBinder x (Code.and p q) ↔ NoBinder x p ∧ NoBinder x q := by
  unfold NoBinder
  rw [bit_unfold x (Code.and p q)]
  have dm : Code.and p q % 4 = (2 : V) := by simpa [Code.and] using tag_mod (⟪p,q⟫ : V) 2 (by decide)
  have dd : Code.and p q / 4 = ⟪p,q⟫ := by simpa [Code.and] using tag_div (⟪p,q⟫ : V) 2 (by decide)
  simp [noBinderStep, Program.k, Program.par, Program.acc, dm, dd]
  change (if nth (Program.tab noBinderStep (Code.and p q) x) p = 1
    then nth (Program.tab noBinderStep (Code.and p q) x) q else 0) = 1 ↔ _
  rw [prev x _ _ (lt_andL p q), prev x _ _ (lt_andR p q)]
  by_cases h : bit x p = 1 <;> simp [h]

@[simp] theorem noBinder_all (x y p : V) : NoBinder x (allQ y p) ↔ y ≠ x ∧ NoBinder x p := by
  unfold NoBinder
  rw [bit_unfold x (allQ y p)]
  have dm : allQ y p % 4 = (3 : V) := by simpa [allQ] using tag_mod (⟪y,p⟫ : V) 3 (by decide)
  have dd : allQ y p / 4 = ⟪y,p⟫ := by simpa [allQ] using tag_div (⟪y,p⟫ : V) 3 (by decide)
  simp [noBinderStep, Program.k, Program.par, Program.acc, dm, dd]
  change (if y = x then (0 : V) else nth (Program.tab noBinderStep (allQ y p) x) p) = 1 ↔ _
  rw [prev x _ _ (lt_allQF y p)]
  by_cases h : y = x <;> simp [h]

@[simp] theorem noBinder_or (x p q : V) : NoBinder x (Code.or p q) ↔ NoBinder x p ∧ NoBinder x q := by
  change NoBinder x (neg (Code.and (neg p) (neg q))) ↔ _
  simp

@[simp] theorem noBinder_ex (x y p : V) : NoBinder x (exQ y p) ↔ y ≠ x ∧ NoBinder x p := by
  unfold exQ
  simp

theorem noBinder_replace (v x r : V) : ∀ p : V,
    NoBinder v (replace x r p) ↔ NoBinder v p := by
  apply paStrong
  · unfold NoBinder bit; arith_def
  intro p ih
  rcases formulaCases p with ⟨l,u,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨y,p,rfl⟩
  · simp
  · simp [ih p (lt_negF p)]
  · simp [ih p (lt_andL p q), ih q (lt_andR p q)]
  · by_cases h : y = x <;> simp [h, ih p (lt_allQF y p)]

set_option maxHeartbeats 800000 in
theorem replaceTerm_freshRename {x y r : V} :
    ∀ t : V, replaceTerm y 0 t = t →
      replaceTerm y r (replaceTerm x (variableTerm y) t) = replaceTerm x r t := by
  apply paStrong
  · arith_def
  intro t ih ht
  rcases termCases t with rfl | ⟨v,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨p,q,rfl⟩
  · simp
  · have hy : v ≠ y := by
      intro h; subst v
      exact (variableTerm_ne_zero y) (by simpa using ht.symm)
    by_cases hx : v = x <;> simp [hx,hy]
  · have hp := succ_inj (by simpa only [sub_succ] using ht)
    simp [ih p (lt_succT p) hp]
  · have hp := add_inj (by simpa only [Code.sub_add] using ht)
    simp [ih p (lt_addL p q) hp.1, ih q (lt_addR p q) hp.2]
  · have hp := mul_inj (by simpa only [Code.sub_mul] using ht)
    simp [ih p (lt_mulL p q) hp.1, ih q (lt_mulR p q) hp.2]

set_option maxHeartbeats 1000000 in
/-- Capture-free cancellation of the temporary binder name. Free freshness
alone would not suffice: a binder for y could capture the inserted name. -/
theorem freshRename_cancel {x y r : V} :
    ∀ p : V, NoBinder y p → replace y 0 p = p →
      replace y r (replace x (variableTerm y) p) = replace x r p := by
  apply paStrong
  · unfold NoBinder bit; arith_def
  intro p ih hbind hfree
  rcases formulaCases p with ⟨u,v,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨z,p,rfl⟩
  · have h := eqn_inj (by simpa only [sub_eqn] using hfree)
    simp [replaceTerm_freshRename u h.1, replaceTerm_freshRename v h.2]
  · have h := neg_inj (by simpa only [Code.sub_neg] using hfree)
    simp [ih p (lt_negF p) (noBinder_neg _ _ |>.mp hbind) h]
  · have h := and_inj (by simpa only [sub_and] using hfree)
    have hb := (noBinder_and _ _ _).mp hbind
    simp [ih p (lt_andL p q) hb.1 h.1, ih q (lt_andR p q) hb.2 h.2]
  · have hb := (noBinder_all _ _ _).mp hbind
    have hp := (allQ_inj (by simpa only [sub_allQ, if_neg hb.1] using hfree)).2
    by_cases h : z = x
    · rw [sub_allQ x (variableTerm y), if_pos h, sub_allQ x r, if_pos h]
      exact subFormulaTest _ _ _ (Or.inl hfree)
    · simp [h,hb.1,ih p (lt_allQF z p) hb.2 hp]

end PropSnd.Reflection
