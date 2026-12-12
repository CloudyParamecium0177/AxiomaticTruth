import PropSnd.Reflection.FoundationTruthChart
import PropSnd.Reflection.FoundationFreshRename

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
open private subFormulaTest subTermTest from PropSnd.Arithmetic.Legality
open private lt_succT lt_addL lt_addR lt_mulL lt_mulR lt_negF lt_andL lt_andR lt_allQF from PropSnd.Hilbert.ClosedSubst
set_option maxHeartbeats 1600000

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private noncomputable def upd (e x a : V) : V := concat e ⟪x,a⟫

private theorem upd_swapLookup {e x y a b : V} (h : x ≠ y) (w : V) :
    lookupE (upd (upd e x a) y b) w = lookupE (upd (upd e y b) x a) w := by
  by_cases hwy : y = w
  · subst w
    simp [upd, lookupE_concat, h]
  · by_cases hwx : x = w
    · subst w
      simp [upd, lookupE_concat, Ne.symm h]
    · simp [upd, lookupE_concat, hwy, hwx]

private theorem tval_replace (v r e : V) :
    ∀ t : V, tvalE e (replaceTerm v r t) = tvalE (upd e v (tvalE e r)) t := by
  apply paStrong
  · unfold upd
    arith_def
  intro t ih
  rcases termCases t with rfl | ⟨x,rfl⟩ | ⟨u,rfl⟩ | ⟨u,w,rfl⟩ | ⟨u,w,rfl⟩
  · simp
  · by_cases h : x = v
    · subst x; simp [upd, lookupE_concat]
    · simp [upd, lookupE_concat, Ne.symm h, h]
  · rw [sub_succ, tvalE_succ, tvalE_succ, ih _ (lt_succT _)]
  · rw [Code.sub_add, tvalE_add, tvalE_add, ih _ (lt_addL _ _), ih _ (lt_addR _ _)]
  · rw [Code.sub_mul, tvalE_mul, tvalE_mul, ih _ (lt_mulL _ _), ih _ (lt_mulR _ _)]

/-- No binder of the formula captures a variable of the inserted term. -/
def SubstSafe (r p : V) : Prop := ∀ x, OccT x r → NoBinder x p

instance SubstSafe_definable : Language.DefinableRel ℒₒᵣ (SubstSafe (V := V)) := by
  unfold SubstSafe OccT
  arith_def

private theorem dx_upd_ignored (D : V → V → Prop) {p e x a : V}
    (h : replace x 0 p = p) : Dx D p (upd e x a) ↔ Dx D p e := by
  apply Dx_congr
  intro z hz
  have hn : x ≠ z := by
    intro k
    subst z
    exact (freeIn_iff_zero _ _).mp hz h
  simp [upd, lookupE_concat, hn]

private theorem dx_upd_last (D : V → V → Prop) (p e x a b : V) :
    Dx D p (upd (upd e x a) x b) ↔ Dx D p (upd e x b) := by
  apply Dx_congr
  intro z _
  by_cases hz : x = z <;> simp [upd, lookupE_concat, hz]

private theorem tval_upd_ignored (r e x a : V) (h : ¬ OccT x r) :
    tvalE (upd e x a) r = tvalE e r := by
  apply tvalE_congr
  intro w hw
  have hn : x ≠ w := fun eq => h (eq.symm ▸ hw)
  simp [upd, lookupE_concat, hn]

private noncomputable def spare (x r p : V) := x + r + p + replace x r p + 1

private theorem spare_gt (x r p : V) :
    x < spare x r p ∧ r < spare x r p ∧ p < spare x r p ∧ replace x r p < spare x r p := by
  have h1 : x ≤ x + r + p + replace x r p := le_trans le_self_add (le_trans le_self_add le_self_add)
  have h2 : r ≤ x + r + p + replace x r p := le_trans le_add_self (le_trans le_self_add le_self_add)
  have h3 : p ≤ x + r + p + replace x r p := le_trans le_add_self le_self_add
  have h4 : replace x r p ≤ x + r + p + replace x r p := le_add_self
  exact ⟨lt_succ_iff_le.mpr h1, lt_succ_iff_le.mpr h2, lt_succ_iff_le.mpr h3, lt_succ_iff_le.mpr h4⟩

private noncomputable def comparison (x r p : V) : V :=
  let y := spare x r p
  allQ y (Code.imp (eqn (variableTerm y) r)
    (Code.iffCode (replace x r p)
      (allQ x (Code.imp (eqn (variableTerm x) (variableTerm y)) p))))

private theorem dx_eqv {D : V → V → Prop} (cs : CSClauses D) (p q e : V) :
    Dx D (Code.iffCode p q) e ↔ (Dx D p e ↔ Dx D q e) := by
  change Dx D (Code.and (Code.imp p q) (Code.imp q p)) e ↔ _
  rw [Dx_and cs, Dx_imp cs, Dx_imp cs]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩

private theorem comparison_semantics {D : V → V → Prop} (cs : CSClauses D) (x r p e : V) :
    Dx D (comparison x r p) e ↔
      (Dx D (replace x r p) e ↔ Dx D p (upd e x (tvalE e r))) := by
  let y := spare x r p
  have h := spare_gt x r p
  have hyx : x ≠ y := h.1.ne
  have hyr : ¬ OccT y r := fun hr => hr (subTermTest _ _ _ (Or.inr h.2.1))
  have hyp : replace y 0 p = p := subFormulaTest _ _ _ (Or.inr h.2.2.1)
  have hyp' : replace y 0 (replace x r p) = replace x r p := subFormulaTest _ _ _ (Or.inr h.2.2.2)
  change Dx D (allQ y (Code.imp (eqn (variableTerm y) r)
    (Code.iffCode (replace x r p)
      (allQ x (Code.imp (eqn (variableTerm x) (variableTerm y)) p))))) e ↔ _
  rw [Dx_allQ cs]
  have inner (a : V) :
      Dx D (Code.iffCode (replace x r p)
        (allQ x (Code.imp (eqn (variableTerm x) (variableTerm y)) p))) (upd e y a) ↔
        (Dx D (replace x r p) e ↔ Dx D p (upd e x a)) := by
    rw [dx_eqv cs, dx_upd_ignored D hyp', Dx_allQ cs]
    refine iff_congr Iff.rfl ?_
    have hlookup (b : V) :
        Dx D (Code.imp (eqn (variableTerm x) (variableTerm y)) p) (upd (upd e y a) x b) ↔
          (b = a → Dx D p (upd e x b)) := by
      rw [Dx_imp cs, Dx_eqn cs, tvalE_var, tvalE_var]
      rw [show lookupE (upd (upd e y a) x b) x = b by simp [upd,lookupE_concat],
        show lookupE (upd (upd e y a) x b) y = a by simp [upd,lookupE_concat,hyx]]
      have env' : Dx D p (upd (upd e y a) x b) ↔ Dx D p (upd (upd e x b) y a) :=
        Dx_congr D (fun w _ => (upd_swapLookup (e := e) (a := b) (b := a) hyx w).symm)
      rw [env', dx_upd_ignored D hyp]
    simp_rw [show ∀ b : V, Dx D (Code.imp (eqn (variableTerm x) (variableTerm y)) p) (concat (upd e y a) ⟪x,b⟫) ↔ (b = a → Dx D p (upd e x b)) from hlookup]
    exact ⟨fun h => h a rfl, fun h b eq => eq.symm ▸ h⟩
  have outer (a : V) :
      Dx D (Code.imp (eqn (variableTerm y) r)
        (Code.iffCode (replace x r p)
          (allQ x (Code.imp (eqn (variableTerm x) (variableTerm y)) p)))) (upd e y a) ↔
        (a = tvalE e r → (Dx D (replace x r p) e ↔ Dx D p (upd e x a))) := by
    rw [Dx_imp cs, Dx_eqn cs, tvalE_var, tval_upd_ignored _ _ _ _ hyr, inner]
    simp [upd, lookupE_concat]
  change (∀ a, Dx D (Code.imp (eqn (variableTerm y) r)
    (Code.iffCode (replace x r p)
      (allQ x (Code.imp (eqn (variableTerm x) (variableTerm y)) p)))) (upd e y a)) ↔ _
  rw [forall_congr' outer]
  exact ⟨fun h => h _ rfl, fun h a eq => eq.symm ▸ h⟩

private theorem dx_dense {D : V → V → Prop} (f e : V) :
    ∃ a, len a = f+1 ∧ (Dx D f (namedEnv (f+1) a) ↔ Dx D f e) := by
  haveI : Language.DefinableFunction₁ ℒₒᵣ (lookupE e) := by arith_def
  obtain ⟨a,ha,hs⟩ := definable_rows (lookupE e) (f+1)
  refine ⟨a,ha, Dx_congr D ?_⟩
  intro x hx
  have hx' : x < f+1 := by
    by_contra nh
    exact ((freeIn_iff_zero _ _).mp hx)
      (subFormulaTest _ _ _ (Or.inr (lt_of_lt_of_le (by simp : f < f+1) (le_of_not_gt nh))))
  exact (namedEnv_lookup_lt hx').trans (hs x hx')

private theorem codeClosure_truth_allEnv {T : V → Prop} (cl : Clauses T)
    (ind : ThetaInduction T) (f : V) :
    T (oldBoundClosure (f+1) f) ↔ ∀ e, Dx (Dof T) f e := by
  rw [oldBoundClosure_valuations cl ind]
  · constructor
    · intro h e
      obtain ⟨a,ha,hread⟩ := dx_dense f e
      exact hread.mp (h a ha)
    · intro h a _
      exact h _
  · intro x r h
    exact subFormulaTest _ _ _ (Or.inr (lt_of_lt_of_le (by simp) h))

local instance comparison_definable (x r : V) :
    Language.DefinableFunction₁ ℒₒᵣ (comparison x r : V → V) := by
  unfold comparison spare Code.iffCode PropSnd.Sequent.Connectives.iff Code.conn
    PropSnd.Sequent.Connectives.imp variableTerm eqn allQ
  arith_def

open scoped Classical in
private noncomputable def substRow (x r p : V) : V :=
  if SubstSafe r p then
    oldBoundClosure (comparison x r p+1) (comparison x r p)
  else zeroEq

local instance substRow_definable (x r : V) :
    Language.DefinableFunction₁ ℒₒᵣ (substRow x r : V → V) := by
  have h : Language.DefinableRel ℒₒᵣ (fun z p : V =>
      (SubstSafe r p ∧ z = oldBoundClosure (comparison x r p+1) (comparison x r p)) ∨
      (¬SubstSafe r p ∧ z = zeroEq)) := by
    unfold zeroEq eqn
    arith_def
  exact h.of_iff (fun v => by by_cases hs : SubstSafe r (v 1) <;> simp [substRow,hs])

private theorem substRow_truth {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (x r p : V) :
    T (substRow x r p) ↔
    (SubstSafe r p → ∀ e, (Dx (Dof T) (replace x r p) e ↔
      Dx (Dof T) p (upd e x (tvalE e r)))) := by
  have cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  by_cases hs : SubstSafe r p
  · rw [substRow, if_pos hs, codeClosure_truth_allEnv cl ind, imp_iff_right hs]
    exact forall_congr' (fun e => comparison_semantics cs x r p e)
  · rw [substRow, if_neg hs]
    exact ⟨fun _ nope => (hs nope).elim, fun _ => cl.toAtomBool.atomTrue⟩

/-- Capture-safe term substitution preserves actual named satisfaction in
the original predicate. The induction is on an internally coded sequence of
closed comparison sentences, not on a formula containing external Dx. -/
theorem dx_captureSafe_subst {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p r : V} (hs : SubstSafe r p) (x e : V) :
    Dx (Dof T) (replace x r p) e ↔ Dx (Dof T) p (concat e ⟪x,tvalE e r⟫) := by
  let D := Dof T
  have cs : CSClauses D := Dof_clauses ((wclauses_num_iff T).mpr cl)
  have main : ∀ i < p+1, T (substRow x r i) := by
    apply definable_truth_trace ind (substRow x r)
    intro i _ ih
    rw [substRow_truth cl ind]
    intro hi u
    change Dx D (replace x r i) u ↔ Dx D i (upd u x (tvalE u r))
    have row (q : V) (hq : q < i) (safe : SubstSafe r q) (v : V) :
        Dx D (replace x r q) v ↔ Dx D q (upd v x (tvalE v r)) :=
      (substRow_truth cl ind x r q).mp (ih q hq) safe v
    rcases formulaCases i with ⟨a,b,rfl⟩ | ⟨q,rfl⟩ | ⟨q,s,rfl⟩ | ⟨y,q,rfl⟩
    · rw [sub_eqn, Dx_eqn cs, Dx_eqn cs, tval_replace, tval_replace]
    · have hq : SubstSafe r q := fun y hy => (noBinder_neg _ _).mp (hi y hy)
      rw [Code.sub_neg, Dx_neg cs, Dx_neg cs, row q (lt_negF q) hq]
    · have hq : SubstSafe r q := fun y hy => ((noBinder_and _ _ _).mp (hi y hy)).1
      have hsq : SubstSafe r s := fun y hy => ((noBinder_and _ _ _).mp (hi y hy)).2
      rw [sub_and, Dx_and cs, Dx_and cs, row q (lt_andL _ _) hq, row s (lt_andR _ _) hsq]
    · by_cases eq : y = x
      · subst y
        rw [sub_allQ, if_pos rfl]
        exact (dx_upd_ignored D (by simp [sub_allQ])).symm
      · have hq : SubstSafe r q := fun z hz => ((noBinder_all _ _ _).mp (hi z hz)).2
        have hnot : ¬ OccT y r := fun hh => ((noBinder_all _ _ _).mp (hi y hh)).1 rfl
        rw [sub_allQ, if_neg eq, Dx_allQ cs, Dx_allQ cs]
        apply forall_congr'
        intro a
        change Dx D (replace x r q) (upd u y a) ↔ Dx D q (upd (upd u x (tvalE u r)) y a)
        rw [row q (lt_allQF _ _) hq, tval_upd_ignored _ _ _ _ hnot]
        exact Dx_congr D (fun z _ => upd_swapLookup eq z)
  exact (substRow_truth cl ind x r p).mp (main p (by simp)) hs e

end PropSnd.Reflection
