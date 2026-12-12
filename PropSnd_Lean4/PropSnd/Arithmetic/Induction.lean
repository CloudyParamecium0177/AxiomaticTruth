import PropSnd.Arithmetic.Programs

namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V]

instance fromPA [h : V ⊧ₘ* 𝗣𝗔] : V ⊧ₘ* 𝗜𝚺₁ := models_of_subtheory h

/-- Induction for a formula of the *arithmetic* language with parameters.
The type of the definability witness does not contain a truth symbol. -/
@[elab_as_elim] theorem paInd [h : V ⊧ₘ* 𝗣𝗔] {P : V → Prop}
    (arith : Language.DefinablePred ℒₒᵣ P) (z : P 0) (step : ∀ n, P n → P (n+1)) :
    ∀ n, P n := by
  haveI : V ⊧ₘ* InductionScheme ℒₒᵣ Set.univ := models_of_subtheory h
  refine @InductionScheme.succ_induction V _ Set.univ _ P ?_ z step
  letI : Inhabited V := ⟨0⟩
  rcases arith with ⟨φ, hp⟩
  exact ⟨φ.enumarateFVar, (Rew.rewriteMap φ.idxOfFVar) ▹ φ, by trivial,
    by intro x; simp [Semiformula.eval_rewriteMap, hp.iff]⟩

/-- Forgetting a Σ₁ bound preserves first-order arithmetic definability. -/
instance (priority := low) fromSigma {n : Nat} {R : (Fin n → V) → Prop}
    [h : 𝚺₁.Definable R] : Language.Definable ℒₒᵣ R := by
  rcases h with ⟨φ, h⟩
  exact ⟨φ.val, h⟩

variable [V ⊧ₘ* 𝗣𝗔]

instance progDef (p : Program) : Language.DefinableFunction₁ ℒₒᵣ (p.eval : V → V) :=
  fromSigma (h := (Program.impl p).spec.to_definable)

macro "arith_def" : tactic =>
  `(tactic| first | assumption | exact inferInstance | definability)

namespace Program

noncomputable def tab (f : Program) (n t : V) :=
  (recN zero (snoc acc f)).eval ⟪n,t⟫

@[simp] theorem tab_zero (f : Program) (t : V) : tab f 0 t = 0 := by simp [tab]
@[simp] theorem tab_succ (f : Program) (n t : V) :
    tab f (n+1) t = concat (tab f n t) (f.eval ⟪n,⟪tab f n t,t⟫⟫) := by
  rw [tab, eval_rec_succ]
  simp [tab, acc]

instance tabDef (f : Program) : Language.DefinableFunction₂ ℒₒᵣ (tab (V := V) f) := by
  unfold tab
  arith_def

@[simp] theorem len_tab (f : Program) (n t : V) : len (tab f n t) = n := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => simp [ih]

theorem tab_entry (f : Program) (n t i : V) (hi : i < n) :
    nth (tab f n t) i = f.eval ⟪i, ⟪tab f i t, t⟫⟫ := by
  induction n using paInd
  · arith_def
  case z => simp at hi
  case step n ih =>
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
    · rw [tab_succ, concat_nth_lt _ _ (by simpa using h)]
      exact ih h
    · simp [tab_succ, concat_nth_len' _ _ (len_tab f i t)]

theorem eval_below (f n t : Program) (x : V) :
    (byCode f n t).eval x =
      f.eval ⟪n.eval x, ⟪tab f (n.eval x) (t.eval x), t.eval x⟫⟫ :=
  tab_entry f (n.eval x + 1) (t.eval x) (n.eval x) (by simp)

end Program
end PropSnd.Arithmetic
