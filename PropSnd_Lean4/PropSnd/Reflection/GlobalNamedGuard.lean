import PropSnd.Hilbert.Outer
import PropSnd.Hilbert.ClosedSubst

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The old paper language has no primitive order atom. The reserve variable
is explicit to avoid silently capturing a variable in either input term. -/
noncomputable def guardLess (w t u : V) : V :=
  exQ w (eqn (Code.add t (Code.succ (variableTerm w))) u)

theorem guardLess_subst {x w t u r : V} (h : w ≠ x) :
    replace x r (guardLess w t u) =
      guardLess w (replaceTerm x r t) (replaceTerm x r u) := by
  simp [guardLess, h]

theorem guardLess_num_closed (w a b : V) : Sent (guardLess w (num a) (num b)) := by
  apply sent_ex
  intro x r hx
  simp [hx.symm]

theorem guardLess_closed {w t u : V} (ht : ClosedTerm t) (hu : ClosedTerm u) :
    Sent (guardLess w t u) := by
  apply sent_ex
  intro x r hx
  simp [hx.symm, ht x r, hu x r]

/-- Definitional elimination of order on arbitrary internally coded closed
terms, not merely on the selected numeral representatives. -/
theorem guardLess_truth {T : V → Prop} (cl : Clauses T) (w : V)
    {t u : V} (ht : ClosedTerm t) (hu : ClosedTerm u) :
    T (guardLess w t u) ↔ value t < value u := by
  have hc (j : V) : ClosedTerm (Code.add t (Code.succ (num j))) := by
    intro x r
    simp [ht x r]
  unfold guardLess
  rw [cl.existential (by
    intro x r hx
    simp [hx.symm, ht x r, hu x r]) (by
    intro j x r
    simp [ht w (num j), hu w (num j), ht x r, hu x r])]
  simp only [sub_eqn, Code.sub_add, ht w _, hu w _, sub_succ, sub_variableTerm,
    if_true, cl.atom _ _ (hc _) hu, val_add, val_succ, val_num]
  constructor
  · rintro ⟨j, e⟩
    rw [← e]
    simp
  · intro h
    obtain ⟨j,e⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr h)
    exact ⟨j, by simpa [add_assoc, add_comm j] using e.symm⟩

theorem guardLess_num_truth {T : V → Prop} (cl : Clauses T) (w a b : V) :
    T (guardLess w (num a) (num b)) ↔ a < b := by
  simpa only [val_num] using guardLess_truth cl w (num_closed a) (num_closed b)

/-- Literal fixed-bound, single-slot constructor; its guard is part of the
arithmetic code, not a semantic side condition. -/
noncomputable def namedBall (x reserve p b : V) : V :=
  allQ x (imp (guardLess reserve (variableTerm x) (num b)) p)

/-- Exact one-step Łełyk guarded quantifier truth in the actual old numeral
CT language. Nested instances can pick one reserve name distinct from all
the binding slots. -/
theorem namedBall_truth {T : V → Prop} (cl : Clauses T) {x reserve p : V}
    (h : reserve ≠ x) (hp : Only x p) (b : V) :
    T (namedBall x reserve p b) ↔ ∀ a < b, T (replace x (num a) p) := by
  have onlyG : Only x (guardLess reserve (variableTerm x) (num b)) := by
    intro z r hz
    by_cases he : reserve = z
    · simp [guardLess, he]
    · rw [guardLess_subst he]
      simp [hz.symm]
  have q : Sent (namedBall x reserve p b) := by
    apply sent_all
    intro z r hz
    simp [onlyG z r hz, hp z r hz]
  rw [namedBall, cl.allQ _ _ q]
  apply forall_congr'
  intro a
  rw [sub_imp, guardLess_subst h]
  simp only [sub_variableTerm, if_true, sub_num]
  have sp := sentInstance (sent_all hp) a
  rw [cl.impl (guardLess_num_closed _ _ _) sp, guardLess_num_truth cl]


/-- Open counterpart of `namedBall`: the same common guard is passed
through every binder, with a distinct reserve variable local to order. -/
noncomputable def namedBallOpen (x guard reserve p : V) : V :=
  allQ x (imp (guardLess reserve (variableTerm x) (variableTerm guard)) p)

theorem namedBallOpen_instance {x guard reserve p : V} (hx : x ≠ guard)
    (hr : reserve ≠ guard) (b : V) :
    replace guard (num b) (namedBallOpen x guard reserve p) =
      namedBall x reserve (replace guard (num b) p) b := by
  simp [namedBallOpen, namedBall, hx, guardLess_subst hr]

/-- A first-order substitution through the encoded order test, with
the capture side condition stated rather than left implicit. -/
theorem guardLess_instance {w x t u r : V} (h : w ≠ x) :
    replace x r (guardLess w t u) =
      guardLess w (replaceTerm x r t) (replaceTerm x r u) :=
  guardLess_subst h

end PropSnd.Reflection
