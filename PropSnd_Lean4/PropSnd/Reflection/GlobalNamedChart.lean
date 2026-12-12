import PropSnd.Reflection.GlobalNamedPrefix
import PropSnd.Reflection.GlobalNamedGuardAssignment
import PropSnd.Witness.SatInterp
import PropSnd.Hilbert.ArithmeticTruthTrace

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- A uniform chart is a code of a single sentence, formed with the exact
old outer disjunction applied to the negated rows. -/
def namedBoxP (row n x : Program) : Program :=
  .neg (.call (.selector .arg) (.loop n x .zero (.snoc Program.acc (.neg (.call row (.pair Program.par Program.k))))))

noncomputable def namedBox (row : Program) (n x : V) : V :=
  (namedBoxP row (.fst .arg) (.snd .arg)).eval ⟪n,x⟫

private def negRow (row : Program) : Program := .neg (.call row (.pair Program.par Program.k))

private theorem negRow_nth (row : Program) {n x j : V} (hj : j < n) :
    nth (Program.tab (negRow row) n x) j = Code.neg (row.eval ⟪x,j⟫) := by
  rw [Program.tab_entry _ _ _ _ hj]
  simp [negRow, Program.par, Program.k, Program.neg, Program.tag, Code.neg]

private theorem namedBox_eq (row : Program) (n x : V) :
    namedBox row n x = Code.neg (D (Program.tab (negRow row) n x)) := by
  unfold namedBox namedBoxP
  simp [Program.neg, Program.tag, Code.neg, D, Program.loop, Program.tab, negRow]
  
theorem namedBox_sent (row : Program) (n x : V)
    (legal : ∀ j < n, Sent (row.eval ⟪x,j⟫)) :
    Sent (namedBox row n x) := by
  rw [namedBox_eq]
  apply sentNeg
  apply sentD
  intro j hj
  rw [Program.len_tab] at hj
  rw [negRow_nth row hj]
  exact sentNeg _ (legal j hj)

theorem namedBox_truth {T : V → Prop} (cl : Clauses T) (od : OuterDisj T)
    (row : Program) (n x : V) (legal : ∀ j < n, Sent (row.eval ⟪x,j⟫)) :
    T (namedBox row n x) ↔ ∀ j < n, T (row.eval ⟪x,j⟫) := by
  have hs : SentSeq (Program.tab (negRow row) n x) := by
    intro j hj
    rw [Program.len_tab] at hj
    rw [negRow_nth row hj]
    exact sentNeg _ (legal j hj)
  rw [namedBox_eq, cl.neg _ (sentD _ hs), od _ hs, Program.len_tab]
  push Not
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  rw [negRow_nth row hj, cl.neg _ (legal j hj)]
  exact not_not

theorem namedBoxP_eval (row n x : Program) (u : V) :
    (namedBoxP row n x).eval u = namedBox row (n.eval u) (x.eval u) := by
  simp [namedBoxP, namedBox, Program.neg, Program.tag, Program.loop]

/-- Arithmetic rows do not ask for an externally supplied truth sequence:
the model itself has the internally finite vector of every row. -/
theorem namedProgramTrace {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    {T : V → Prop} (ind : ThetaInduction T) (row : Program) (x k : V)
    (base : T (row.eval ⟪x,0⟫))
    (step : ∀ i < k, T (row.eval ⟪x,i⟫) → T (row.eval ⟪x,i+1⟫)) :
    T (row.eval ⟪x,k⟫) := by
  let r := Program.call row (Program.pair Program.par Program.k)
  have h : ∀ i < k+1, nth (Program.tab r (k+1) x) i = row.eval ⟪x,i⟫ := by
    intro i hi
    rw [Program.tab_entry _ _ _ _ hi]
    simp [r, Program.par, Program.k]
  have all := strong_truth_trace ind (Program.tab r (k+1) x) (by
    intro i hi ih
    rw [Program.len_tab] at hi
    rw [h i hi]
    by_cases hi0 : i = 0
    · simpa [hi0] using base
    · obtain ⟨j,rfl⟩ := zero_or_succ i |>.resolve_left hi0
      have hj : j < k := by simpa using hi
      have hj' : j < k+1 := lt_trans hj (by simp)
      have prev := ih j (by simp)
      rw [h j hj'] at prev
      exact step j hj prev)
  have hk : k < len (Program.tab r (k+1) x) := by simp
  simpa only [h k (by simp)] using all k hk

/-- Closing the canonical restriction of an environment always produces a
sentence. It is exactly the truth readout of old numeral satisfaction. -/
def namedReaderP (p e : Program) : Program :=
  .call closeP (.pair p (.call restrFvlP (.pair e p)))

theorem namedReaderP_eval (p e : Program) (u : V) :
    (namedReaderP p e).eval u =
      close (p.eval u) (Witness.restr (e.eval u) (fvl (p.eval u))) := by
  simp [namedReaderP]

theorem namedReaderP_sent (p e : Program) (u : V) : Sent ((namedReaderP p e).eval u) := by
  rw [namedReaderP_eval]
  exact sent_close (legal_restr _ _)

theorem namedReaderP_truth (T : V → Prop) (p e : Program) (u : V) :
    T ((namedReaderP p e).eval u) ↔ Dx (Dof T) (p.eval u) (e.eval u) := by
  rw [namedReaderP_eval]
  exact ⟨fun h => ⟨legal_restr _ _,h⟩, fun h => h.2⟩

/-- Fixed numeral guards read the assignment to the current slot, with
no dependence on any other slot. This is the local semantic step used by
the internal chart; the quantified variable need not be fresh in p. -/
theorem dx_namedBall {D : V → V → Prop} (cs : CSClauses D)
    {w x : V} (hw : w ≠ x) (p b e : V) :
    Dx D (namedBall x w p b) e ↔
      ∀ a < b, Dx D p (concat e ⟪x,a⟫) := by
  have readGuard : ∀ env : V, Dx D (guardLess w (variableTerm x) (num b)) env ↔ lookupE env x < b := by
    intro env
    rw [guardLess, Dx_exQ cs]
    simp only [Dx_eqn cs, tvalE_add, tvalE_succ, tvalE_var, lookupE_concat, hw, if_false, if_true]
    have hnum (env' : V) : tvalE env' (num b) = b := by
      induction b using paInd
      · unfold Code.num Code.shift; arith_def
      case z => simp [Code.num]
      case step i ih => rw [show num (i+1) = Code.succ (num i) from shift_succ i 0, tvalE_succ, ih]
    simp only [hnum]
    constructor
    · rintro ⟨j, hh⟩
      rw [← hh]
      simp
    · intro h
      obtain ⟨j,ej⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr h)
      exact ⟨j, by simpa [add_assoc, add_comm j] using ej.symm⟩
  rw [namedBall, Dx_allQ cs]
  apply forall_congr'
  intro a
  rw [Dx_imp cs, readGuard]
  simp [lookupE_concat]

end PropSnd.Reflection
