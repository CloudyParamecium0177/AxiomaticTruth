import PropSnd.Reflection.NamedSemanticSubst

/-! A predicate occurrence in the fixed history template is compiled by
binding the *existing* free argument name of the internal source formula.
This implementation never substitutes an open term into that potentially
nonstandard formula. Capture-avoidance is reduced to freshness of one name
in the arithmetic argument term. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Reflection PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
open PropSnd.Hilbert.Simul
set_option maxHeartbeats 1200000

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def sourceAtomP : Program :=
  let x := Program.fst .arg
  let c := Program.fst (.snd .arg)
  let t := Program.snd (.snd .arg)
  .exQ x (.conj (.eqn (.varTerm x) t) c)

noncomputable def sourceAtom (x c t : V) : V := sourceAtomP.eval ⟪x,⟪c,t⟫⟫

theorem sourceAtom_exact (x c t : V) :
    sourceAtom x c t = exQ x (Code.and (eqn (variableTerm x) t) c) := by
  simp [sourceAtom,sourceAtomP,Program.exQ,Program.neg,Program.allQ,Program.eqn,
    Program.varTerm,Program.conj,Program.tag,Code.exQ,Code.neg,Code.allQ,Code.eqn,
    Code.variableTerm,Code.and]

/-- Under an outer history binder y, the inserted source formula itself
is left literally unchanged. Substitution acts only on the displayed
arithmetic argument. -/
theorem sourceAtom_replace (x c t y r : V)
    (hc : Only x c) (hy : y ≠ x) :
    replace y r (sourceAtom x c t) = sourceAtom x c (replaceTerm y r t) := by
  rw [sourceAtom_exact,sourceAtom_exact]
  simp [exQ,Ne.symm hy,hc y r hy]

theorem sourceAtom_bound_fixed (x c t r : V) :
    replace x r (sourceAtom x c t) = sourceAtom x c t := by
  rw [sourceAtom_exact]
  simp [exQ]

private theorem closedDx {U : V → Prop} {a : V} (h : Sent a) (e : V) :
    Dx (Dof U) a e ↔ U a := by
  have l : len (fvl a) = 0 := by
    by_contra hn
    have hu := fvl_free (f:=a) (i:=0) (pos_iff_ne_zero.mpr hn)
    exact (freeIn_iff_zero _ _).mp hu (h _ 0)
  change Legal a (Witness.restr e (fvl a)) ∧ U (close a (Witness.restr e (fvl a))) ↔ U a
  rw [close,simul,l,simulUpTo_zero]
  exact and_iff_right (legal_restr _ _)

private theorem closedTerm_value_env (e t : V) (ht : ClosedTerm t) :
    tvalE e t = value t := by
  have hd : DistinctUpTo (len (0:V)) 0 := by
    intro i hi
    simp at hi
  have h := value_simulTerm (xs := (0:V)) (α := 0) hd rfl t
  rw [show len (0:V) = 0 by simp,simulTermUpTo_zero] at h
  rw [h]
  exact tvalE_congr _ _ _ (fun y hy => False.elim (hy (ht y 0)))

private theorem unaryDx {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (x c e a : V) (hc : Only x c) :
    Dx (Dof U) c (concat e ⟪x,a⟫) ↔ U (replace x (num a) c) := by
  have no : SubstSafe (num a) c :=
    fun y ho => False.elim (ho (num_closed a y 0))
  have h := dx_captureSafe_subst cl θ no x e
  have ev : tvalE e (num a) = a := by
    exact (closedTerm_value_env _ _ (num_closed a)).trans (val_num a)
  rw [ev] at h
  exact h.symm.trans (closedDx (sentInstance (sent_all hc) a) e)

theorem sourceAtom_read {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (x c t e : V) (hc : Only x c) (ht : ¬ OccT x t) :
    Dx (Dof U) (sourceAtom x c t) e ↔ U (replace x (num (tvalE e t)) c) := by
  have cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
  rw [sourceAtom_exact,Dx_exQ cs]
  have arow (a : V) :
      Dx (Dof U) (Code.and (eqn (variableTerm x) t) c) (concat e ⟪x,a⟫) ↔
        a = tvalE e t ∧ U (replace x (num a) c) := by
    have tv : tvalE (concat e ⟪x,a⟫) t = tvalE e t := by
      apply tvalE_congr
      intro y hy
      have ne : x ≠ y := fun he => ht (he.symm ▸ hy)
      simp [lookupE_concat,ne]
    rw [Dx_and cs,Dx_eqn cs,tv,tvalE_var,lookupE_concat,if_pos rfl,unaryDx cl θ _ _ _ _ hc]
  simp only [arow]
  constructor
  · rintro ⟨a, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, rfl, h⟩

/-- Closed argument case: literal compiled sentence at arbitrary internal
numerical values, evaluated in the original source truth predicate. -/
theorem sourceAtom_closed_read {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (x c t : V) (hc : Only x c) (ht : ClosedTerm t) :
    Sent (sourceAtom x c t) ∧
      (U (sourceAtom x c t) ↔ U (replace x (num (value t)) c)) := by
  have h : Sent (sourceAtom x c t) := by
    rw [sourceAtom_exact]
    apply sent_ex
    intro y r ne
    rw [sub_and,sub_eqn,sub_variableTerm,if_neg (Ne.symm ne),ht y r,hc y r ne]
  refine ⟨h, (closedDx h 0).symm.trans ?_⟩
  rw [sourceAtom_read cl θ x c t 0 hc (fun h => h (ht x 0)),closedTerm_value_env _ _ ht]

end PropSnd.NumeralRule.PositiveHistory
