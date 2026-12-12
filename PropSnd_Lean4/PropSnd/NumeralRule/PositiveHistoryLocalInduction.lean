
import PropSnd.NumeralRule.PositiveHistorySourceAtom
import PropSnd.NumeralRule.PositiveHistorySatScope
import PropSnd.Witness.Satisfaction
import PropSnd.Reflection.GlobalNamedInduction
set_option maxHeartbeats 65000
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def qtWith (a : Fin n → V) : Semiterm L Empty n → V
  | #i => a i
  | &x => x.elim
  | .func .zero _ => 0
  | .func .one _ => Code.succ 0
  | .func .add v => Code.add (qtWith a (v 0)) (qtWith a (v 1))
  | .func .mul v => Code.mul (qtWith a (v 0)) (qtWith a (v 1))

theorem qtWith_replace (x r : V) (a : Fin n → V) : ∀ t : Semiterm L Empty n,
    replaceTerm x r (qtWith a t) = qtWith (fun i => replaceTerm x r (a i)) t
  | #i => rfl
  | &x => x.elim
  | .func .zero _ => by simp [qtWith]
  | .func .one _ => by simp [qtWith]
  | .func .add v => by simp [qtWith,qtWith_replace x r a (v 0),qtWith_replace x r a (v 1)]
  | .func .mul v => by simp [qtWith,qtWith_replace x r a (v 0),qtWith_replace x r a (v 1)]

theorem qtWith_eval (P : V → Prop) (e : V) (a : Fin n → V) : ∀ t : Semiterm L Empty n,
    tvalE e (qtWith a t) = Semiterm.val (expanded P) (fun i => tvalE e (a i)) Empty.elim t
  | #i => by simp [qtWith]
  | &x => x.elim
  | .func .zero _ => by simp [qtWith]; rfl
  | .func .one _ => by simp [qtWith]; rfl
  | .func .add v => by simp [qtWith,qtWith_eval P e a (v 0),qtWith_eval P e a (v 1),Semiterm.val_func]; rfl
  | .func .mul v => by simp [qtWith,qtWith_eval P e a (v 0),qtWith_eval P e a (v 1),Semiterm.val_func]; rfl

/-- Quote expanded arithmetic with each added predicate atom replaced
by the named code c, whose sole free name is 0. Capture is excluded
by the named arithmetic binder base and slot scope conditions. -/
noncomputable def qfWith (c : V) (b : ℕ) : {n : ℕ} → (Fin n → V) → Semisentence L n → V
  | _, _, .verum => Code.eqn 0 0
  | _, _, .falsum => Code.neg (Code.eqn 0 0)
  | _, a, .rel (.inl .eq) v => Code.eqn (qtWith a (v 0)) (qtWith a (v 1))
  | n, a, .rel (.inl .lt) v => qlt (bname b n) (qtWith a (v 0)) (qtWith a (v 1))
  | _, a, .rel (.inr .truth) v => sourceAtom 0 c (qtWith a (v 0))
  | _, a, .nrel (.inl .eq) v => Code.neg (Code.eqn (qtWith a (v 0)) (qtWith a (v 1)))
  | n, a, .nrel (.inl .lt) v => Code.neg (qlt (bname b n) (qtWith a (v 0)) (qtWith a (v 1)))
  | _, a, .nrel (.inr .truth) v => Code.neg (sourceAtom 0 c (qtWith a (v 0)))
  | _, a, .and φ ψ => Code.and (qfWith c b a φ) (qfWith c b a ψ)
  | _, a, .or φ ψ => Code.or (qfWith c b a φ) (qfWith c b a ψ)
  | n, a, .all φ => Code.allQ (bname b n) (qfWith c b (variableTerm (bname b n) :> a) φ)
  | n, a, .ex φ => Code.exQ (bname b n) (qfWith c b (variableTerm (bname b n) :> a) φ)

open private replace_qlt from PropSnd.Witness.FixedFormula

theorem qfWith_fixed (c x r : V) (hc : Only 0 c) (b : ℕ) :
    ∀ {n : ℕ} (φ : Semisentence L n) (a : Fin n → V),
      (∀ i, replaceTerm x r (a i) = a i) → replace x r (qfWith c b a φ) = qfWith c b a φ
  | _, .verum, _, _ => by simp [qfWith]
  | _, .falsum, _, _ => by simp [qfWith]
  | _, .rel (.inl .eq) v, a, ha => by
    simp only [qfWith,sub_eqn,qtWith_replace,funext ha]
  | _, .rel (.inl .lt) v, a, ha => by
    simp only [qfWith,replace_qlt,qtWith_replace,funext ha,ite_self]
  | _, .rel (.inr .truth) v, a, ha => by
    simp only [qfWith]
    by_cases hx : x=0
    · subst x; exact sourceAtom_bound_fixed .. 
    · rw [sourceAtom_replace _ _ _ _ _ hc hx,qtWith_replace,funext ha]
  | _, .nrel (.inl .eq) v, a, ha => by
    simp only [qfWith,Code.sub_neg,sub_eqn,qtWith_replace,funext ha]
  | _, .nrel (.inl .lt) v, a, ha => by
    simp only [qfWith,Code.sub_neg,replace_qlt,qtWith_replace,funext ha,ite_self]
  | _, .nrel (.inr .truth) v, a, ha => by
    simp only [qfWith,Code.sub_neg]
    congr 1
    by_cases hx : x=0
    · subst x; exact sourceAtom_bound_fixed ..
    · rw [sourceAtom_replace _ _ _ _ _ hc hx,qtWith_replace,funext ha]
  | _, .and φ ψ, a, ha => by
    simp only [qfWith,sub_and,qfWith_fixed c x r hc b φ a ha,qfWith_fixed c x r hc b ψ a ha]
  | _, .or φ ψ, a, ha => by
    simp only [qfWith,sub_or,qfWith_fixed c x r hc b φ a ha,qfWith_fixed c x r hc b ψ a ha]
  | n, .all φ, a, ha => by
    simp only [qfWith,sub_allQ]
    split_ifs with hx
    · rfl
    · rw [qfWith_fixed c x r hc b φ _]
      intro i
      cases i using Fin.cases with
      | zero => simp only [Matrix.cons_val_zero,sub_variableTerm,if_neg hx]
      | succ i => exact ha i
  | n, .ex φ, a, ha => by
    simp only [qfWith,sub_ex]
    split_ifs with hx
    · rfl
    · rw [qfWith_fixed c x r hc b φ _]
      intro i
      cases i using Fin.cases with
      | zero => simp only [Matrix.cons_val_zero,sub_variableTerm,if_neg hx]
      | succ i => exact ha i

open private exists_succ_add_iff from PropSnd.Witness.FixedFormula
open private slotFresh_cons cons_tval from PropSnd.Witness.Satisfaction

private theorem qtWith_nozero {n : ℕ} (a : Fin n → V)
    (h : ∀ i r, replaceTerm 0 r (a i) = a i) (t : Semiterm L Empty n) :
    ¬ OccT 0 (qtWith a t) := by
  intro hr
  apply hr
  rw [qtWith_replace,funext (fun i => h i 0)]

private theorem qtWith_cons_nozero {n b : ℕ} (hb : 0<b) {a : Fin n → V}
    (h : ∀ i r, replaceTerm 0 r (a i) = a i) :
    ∀ i r, replaceTerm 0 r ((variableTerm (bname b n) :> a) i) =
      (variableTerm (bname b n) :> a) i := by
  intro i r
  cases i using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero,sub_variableTerm]
    have hbn : (bname b n : V) ≠ 0 := by
      have hpos : 0 < b+n := by omega
      exact (show 0 < (bname b n : V) by exact_mod_cast hpos).ne.symm
    rw [if_neg hbn]
  | succ j => exact h j r

private theorem qtWith_fresh {n b : ℕ} {a : Fin n → V} (ha : SlotFresh b n a)
    (e v : V) (t : Semiterm L Empty n) :
    tvalE (concat e ⟪(bname b n:V),v⟫) (qtWith a t) = tvalE e (qtWith a t) := by
  rw [qtWith_eval (fun _ => False),qtWith_eval (fun _ => False)]
  congr 1; funext i; exact ha i n le_rfl e v

private theorem qfWith_lt {U : V → Prop} (cs : CSClauses (Dof U))
    (c : V) (b : ℕ) {n : ℕ} (a : Fin n → V) (ha : SlotFresh b n a)
    (e : V) (t : Fin 2 → Semiterm L Empty n) :
    Dx (Dof U) (qfWith c b a (.rel (.inl .lt) t)) e ↔
      tvalE e (qtWith a (t 0)) < tvalE e (qtWith a (t 1)) := by
  simp only [qfWith,qlt,Dx_exQ cs]
  have H : (∃ v, Dx (Dof U)
      (eqn (Code.add (succ (variableTerm (bname b n))) (qtWith a (t 0))) (qtWith a (t 1)))
      (concat e ⟪(bname b n : V),v⟫)) ↔
      ∃ v : V, v+1+tvalE e (qtWith a (t 0)) = tvalE e (qtWith a (t 1)) := by
    apply exists_congr; intro v
    rw [Dx_eqn cs,tvalE_add,tvalE_succ,tvalE_var,lookupE_concat,if_pos rfl,qtWith_fresh ha,qtWith_fresh ha]
  rw [H,exists_succ_add_iff]

theorem qfWith_read {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (c : V) (hc : Only 0 c) (b : ℕ) (hb : 0<b) :
    ∀ {n : ℕ} (φ : Semisentence L n) (a : Fin n → V) (_ : SlotFresh b n a)
      (_ : ∀ i r, replaceTerm 0 r (a i) = a i) (e : V),
      Dx (Dof U) (qfWith c b a φ) e ↔
        Semiformula.Eval (expanded (fun x => U (replace 0 (num x) c)))
          (fun i => tvalE e (a i)) Empty.elim φ
  | _, .verum, a, _, _, e => by
    change Dx (Dof U) (eqn 0 0) e ↔ True
    rw [Dx_eqn (Dof_clauses ((wclauses_num_iff U).mpr cl))]
    simp
  | _, .falsum, a, _, _, e => by
    let cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
    change Dx (Dof U) (Code.neg (eqn 0 0)) e ↔ False
    rw [Dx_neg cs,Dx_eqn cs]
    simp
  | _, .rel (.inl .eq) t,a,_,_,e => by
    simp only [qfWith,Dx_eqn (Dof_clauses ((wclauses_num_iff U).mpr cl))]
    rw [qtWith_eval (fun x => U (replace 0 (num x) c)),qtWith_eval (fun x => U (replace 0 (num x) c))]
    rfl
  | _, .rel (.inl .lt) t,a,ha,_,e => by
    rw [qfWith_lt (Dof_clauses ((wclauses_num_iff U).mpr cl)) c b a ha e t]
    rw [qtWith_eval (fun x => U (replace 0 (num x) c)),qtWith_eval (fun x => U (replace 0 (num x) c))]
    rfl
  | _, .rel (.inr .truth) t,a,_,h,e => by
    simp only [qfWith]
    rw [sourceAtom_read cl θ 0 c _ e hc (qtWith_nozero a h (t 0))]
    rw [qtWith_eval (fun x => U (replace 0 (num x) c))]
    rfl
  | _, .nrel (.inl .eq) t,a,_,_,e => by
    let cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
    simp only [qfWith,Dx_neg cs,Dx_eqn cs]
    rw [qtWith_eval (fun x => U (replace 0 (num x) c)),qtWith_eval (fun x => U (replace 0 (num x) c))]
    rfl
  | _, .nrel (.inl .lt) t,a,ha,_,e => by
    let cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
    have ih := qfWith_lt cs c b a ha e t
    simp only [qfWith] at ih ⊢
    rw [Dx_neg cs,ih]
    rw [qtWith_eval (fun x => U (replace 0 (num x) c)),qtWith_eval (fun x => U (replace 0 (num x) c))]
    rfl
  | _, .nrel (.inr .truth) t,a,_,h,e => by
    simp only [qfWith,Dx_neg (Dof_clauses ((wclauses_num_iff U).mpr cl))]
    rw [sourceAtom_read cl θ 0 c _ e hc (qtWith_nozero a h (t 0))]
    rw [qtWith_eval (fun x => U (replace 0 (num x) c))]
    rfl
  | _, .and φ ψ,a,ha,h,e => by
    rw [qfWith,Dx_and (Dof_clauses ((wclauses_num_iff U).mpr cl)),
        qfWith_read cl θ c hc b hb φ a ha h e,qfWith_read cl θ c hc b hb ψ a ha h e]
    rfl
  | _, .or φ ψ,a,ha,h,e => by
    rw [qfWith,Dx_or (Dof_clauses ((wclauses_num_iff U).mpr cl)),
        qfWith_read cl θ c hc b hb φ a ha h e,qfWith_read cl θ c hc b hb ψ a ha h e]
    rfl
  | n, .all φ,a,ha,h,e => by
    rw [qfWith,Dx_allQ (Dof_clauses ((wclauses_num_iff U).mpr cl))] 
    change _ ↔ (∀ v, Semiformula.Eval (expanded (fun x => U (replace 0 (num x) c)))
         (v :> fun i => tvalE e (a i)) Empty.elim φ)
    refine forall_congr' fun v => ?_
    rw [qfWith_read cl θ c hc b hb φ _ (slotFresh_cons ha) (qtWith_cons_nozero hb h),cons_tval ha]
  | n, .ex φ,a,ha,h,e => by
    rw [qfWith,Dx_exQ (Dof_clauses ((wclauses_num_iff U).mpr cl))]
    change _ ↔ (∃ v, Semiformula.Eval (expanded (fun x => U (replace 0 (num x) c)))
         (v :> fun i => tvalE e (a i)) Empty.elim φ)
    refine exists_congr fun v => ?_
    rw [qfWith_read cl θ c hc b hb φ _ (slotFresh_cons ha) (qtWith_cons_nozero hb h),cons_tval ha]

open PropSnd.Reflection
open private unaryDx closedTerm_value_env from PropSnd.NumeralRule.PositiveHistorySourceAtom

/-- Full induction for the predicate locally defined by the single
internal formula c. The induction formula is an arbitrary standard
expanded first-order formula, not a bounded truth-language formula.
For the actual c the only extra hypothesis is one-free-name scope. -/
theorem localPredicate_fullInduction {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (c : V) (hc : Only 0 c) {n : ℕ} (φ : Semisentence L (n+1)) (pars : Fin n → V)
    (base : Semiformula.Eval (expanded (fun x => U (replace 0 (num x) c))) (0 :> pars) Empty.elim φ)
    (step : ∀ x, Semiformula.Eval (expanded (fun x => U (replace 0 (num x) c))) (x :> pars) Empty.elim φ →
      Semiformula.Eval (expanded (fun x => U (replace 0 (num x) c))) ((x+1) :> pars) Empty.elim φ) :
    ∀ x, Semiformula.Eval (expanded (fun x => U (replace 0 (num x) c))) (x :> pars) Empty.elim φ := by
  let a : Fin (n+1) → V := variableTerm 1 :> fun i => num (pars i)
  let f := qfWith c 2 a φ
  have hf : Only 1 f := by
    intro x r hx
    apply qfWith_fixed c x r hc
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [a,Matrix.cons_val_zero,sub_variableTerm,if_neg (Ne.symm hx)]
    | succ j => exact num_closed (pars j) x r
  have h0 : ∀ i r, replaceTerm 0 r (a i) = a i := by
    intro i r
    cases i using Fin.cases with
    | zero =>
      simp only [a,Matrix.cons_val_zero,sub_variableTerm,if_neg Arithmetic.one_ne_zero]
    | succ j => exact num_closed (pars j) 0 r
  have fresh : SlotFresh 2 (n+1) a := by
    intro i m _ e v
    cases i using Fin.cases with
    | zero =>
      simp only [a,Matrix.cons_val_zero,tvalE_var,lookupE_concat]
      rw [if_neg]
      intro h
      have h' : (bname 0 (2+m) : V) = bname 0 1 := by simpa [bname] using h
      have := bname_inj h'
      omega
    | succ j =>
      change tvalE (concat e ⟪(bname 2 m:V),v⟫) (num (pars j)) = tvalE e (num (pars j))
      rw [closedTerm_value_env _ _ (num_closed _),closedTerm_value_env _ _ (num_closed _)]
  have read (x : V) : U (replace 1 (num x) f) ↔
      Semiformula.Eval (expanded (fun y => U (replace 0 (num y) c))) (x :> pars) Empty.elim φ := by
    rw [← unaryDx cl θ 1 f 0 x hf]
    change Dx (Dof U) (qfWith c 2 a φ) (concat 0 ⟪1,x⟫) ↔ _
    rw [qfWith_read cl θ c hc 2 (by decide) φ a fresh h0]
    have ha : (fun i => tvalE (concat 0 ⟪1,x⟫) (a i)) = (x :> pars) := by
      funext i
      cases i using Fin.cases with
      | zero => simp only [a,Matrix.cons_val_zero,tvalE_var,lookupE_concat,if_true]
      | succ j =>
        change tvalE (concat 0 ⟪1,x⟫) (num (pars j)) = pars j
        rw [closedTerm_value_env _ _ (num_closed _),val_num]
    rw [ha]
  intro x
  apply (read x).mp
  exact namedInstance_induction θ 1 f ((read 0).mpr base)
    (fun y hy => (read (y+1)).mpr (step y ((read y).mp hy))) x

noncomputable def localTruthAt (U : V → Prop) (d w : V) : Prop :=
  U (localSatInstanceP.eval ⟪d,w⟫)

theorem localTruthAt_fullInduction {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (d : V) {n : ℕ} (φ : Semisentence L (n+1)) (pars : Fin n → V)
    (base : Semiformula.Eval (expanded (localTruthAt U d)) (0 :> pars) Empty.elim φ)
    (step : ∀ x, Semiformula.Eval (expanded (localTruthAt U d)) (x :> pars) Empty.elim φ →
      Semiformula.Eval (expanded (localTruthAt U d)) ((x+1) :> pars) Empty.elim φ) :
    ∀ x, Semiformula.Eval (expanded (localTruthAt U d)) (x :> pars) Empty.elim φ := by
  have h : localTruthAt U d = fun x => U (replace 0 (num x) (localSatCode d)) := by
    funext x
    rw [localTruthAt,localSatInstance_exact]
  rw [h] at base step ⊢
  exact localPredicate_fullInduction cl θ _ (localSatCode_only d) φ pars base step

end PropSnd.NumeralRule.PositiveHistory
