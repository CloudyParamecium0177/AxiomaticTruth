import PropSnd.Reflection.GlobalNamedGuard

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def guardLessP (w t u : Program) : Program :=
  .exQ w (.eqn (.addTerm t (.succTerm (.varTerm w))) u)

def namedBallP (x reserve p u : Program) : Program :=
  .allQ x (.imp (guardLessP reserve (.varTerm x) u) p)

def namedOpenP : Program :=
  let g := Program.fst Program.par
  .recN (.snd .arg) (namedBallP Program.k (.plus g .one) Program.acc (.varTerm g))

def namedFixedP : Program :=
  let g := Program.fst Program.par
  let b := Program.fst (.snd Program.par)
  .recN (.snd (.snd .arg)) (namedBallP Program.k (.plus g .one) Program.acc (.num b))

noncomputable def namedOpenPrefix (g p k : V) : V :=
  namedOpenP.eval ⟪k,⟪g,p⟫⟫

noncomputable def namedFixedPrefix (g b p k : V) : V :=
  namedFixedP.eval ⟪k,⟪g,⟪b,p⟫⟫⟫

private theorem guardLessP_eval (w t u : Program) (x : V) :
    (guardLessP w t u).eval x = guardLess (w.eval x) (t.eval x) (u.eval x) := by
  simp [guardLessP, guardLess, Program.exQ, Program.eqn, Program.addTerm, Program.succTerm,
    Program.varTerm, Program.allQ, Program.neg, Program.tag, Code.exQ, Code.eqn, Code.add,
    Code.succ, Code.variableTerm, Code.allQ, Code.neg]

private theorem namedBallP_eval (x r p u : Program) (z : V) :
    (namedBallP x r p u).eval z =
      allQ (x.eval z) (imp (guardLess (r.eval z) (variableTerm (x.eval z)) (u.eval z)) (p.eval z)) := by
  simp [namedBallP, Program.allQ, Program.imp, Program.conj, Program.neg, Program.varTerm,
    Program.tag, Code.allQ, Code.neg, Code.and, Code.variableTerm, Code.imp, conn, Sequent.Connectives.imp,
    guardLessP_eval] 

@[simp] theorem namedOpenPrefix_zero (g p : V) : namedOpenPrefix g p 0 = p := by
  simp [namedOpenPrefix, namedOpenP]

@[simp] theorem namedFixedPrefix_zero (g b p : V) : namedFixedPrefix g b p 0 = p := by
  simp [namedFixedPrefix, namedFixedP]

@[simp] theorem namedOpenPrefix_succ (g p k : V) :
    namedOpenPrefix g p (k+1) = namedBallOpen k g (g+1) (namedOpenPrefix g p k) := by
  unfold namedOpenPrefix namedOpenP
  rw [Program.eval_rec_succ]
  simp [namedBallP_eval, Program.k, Program.par, Program.acc, namedBallOpen]

@[simp] theorem namedFixedPrefix_succ (g b p k : V) :
    namedFixedPrefix g b p (k+1) = namedBall k (g+1) (namedFixedPrefix g b p k) b := by
  unfold namedFixedPrefix namedFixedP
  rw [Program.eval_rec_succ]
  simp [namedBallP_eval, Program.k, Program.par, Program.acc, namedBall]

/-- The outer shared bound can be instantiated through the entire internal
prefix without renaming the value slots or identifying co-denoting terms. -/
theorem namedOpenPrefix_instance (g p b : V) :
    ∀ k ≤ g, replace g (num b) (namedOpenPrefix g p k) =
      namedFixedPrefix g b (replace g (num b) p) k := by
  intro k
  induction k using paInd
  · unfold namedOpenPrefix namedFixedPrefix; arith_def
  case z => simp
  case step k ih =>
    intro h
    have hk : k < g := lt_of_lt_of_le (by simp) h
    rw [namedOpenPrefix_succ, namedFixedPrefix_succ,
      namedBallOpen_instance (ne_of_lt hk) (by simp), ih hk.le]


/-- The original matrix only uses free names below g. After k steps the
only possible free names are the not-yet-bound slots and the guard g. -/
theorem namedOpenPrefix_scope (g p : V)
    (hp : ∀ x r, g ≤ x → replace x r p = p) :
    ∀ k ≤ g, ∀ x r, x ≠ g → (x < k ∨ g ≤ x) →
      replace x r (namedOpenPrefix g p k) = namedOpenPrefix g p k := by
  intro k
  induction k using paInd
  · unfold namedOpenPrefix; arith_def
  case z =>
    intro _ x r _ hx
    exact (namedOpenPrefix_zero g p).symm ▸ hp x r (by simpa using hx)
  case step k ih =>
    intro h x r hx hdisj
    have hk : k < g := lt_of_lt_of_le (by simp) h
    rw [namedOpenPrefix_succ]
    unfold namedBallOpen
    by_cases hxx : k = x
    · simp [hxx]
    have kcase : x < k ∨ g ≤ x := hdisj.elim
      (fun hlt => Or.inl (lt_of_le_of_ne (lt_succ_iff_le.mp hlt) (fun he => hxx he.symm))) Or.inr
    have hs : replace x r (guardLess (g+1) (variableTerm k) (variableTerm g)) =
        guardLess (g+1) (variableTerm k) (variableTerm g) := by
      by_cases he : g+1 = x
      · simp [guardLess,he]
      · rw [guardLess_subst he]
        simp [hxx, show g ≠ x from fun he => hx he.symm]
    simp [hxx, hs, ih hk.le x r hx kcase]

noncomputable def oldBoundClosure (g p : V) : V := allQ g (namedOpenPrefix g p g)

theorem oldBoundClosure_sent (g p : V)
    (hp : ∀ x r, g ≤ x → replace x r p = p) : Sent (oldBoundClosure g p) := by
  apply sent_all
  intro x r hx
  exact namedOpenPrefix_scope g p hp g le_rfl x r hx
    (lt_or_ge x g)

theorem oldBoundClosure_truth {T : V → Prop} (cl : Clauses T) (g p : V)
    (hp : ∀ x r, g ≤ x → replace x r p = p) :
    T (oldBoundClosure g p) ↔ ∀ b, T (namedFixedPrefix g b p g) := by
  rw [oldBoundClosure, cl.allQ _ _ (oldBoundClosure_sent g p hp)]
  exact forall_congr' fun b => by rw [namedOpenPrefix_instance g p b g le_rfl, hp _ _ le_rfl]

end PropSnd.Reflection
