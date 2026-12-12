import PropSnd.Reflection.GlobalNamedChart

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code
set_option maxHeartbeats 600000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Plain open disjunction, without selector binders that could capture names. -/
def namedFoldP : Program :=
  .recN (.neg (.eqn .zero .zero))
    (.disj Program.acc (.entry Program.par Program.k))

noncomputable def namedFold (s k : V) : V := namedFoldP.eval ⟪k,s⟫

@[simp] theorem namedFold_zero (s : V) : namedFold s 0 = Code.neg zeroEq := by
  simp [namedFold, namedFoldP, Program.neg, Program.eqn, Program.tag, zeroEq, Code.neg, Code.eqn]

@[simp] theorem namedFold_succ (s k : V) :
    namedFold s (k+1) = Code.or (namedFold s k) (nth s k) := by
  unfold namedFold namedFoldP
  rw [Program.eval_rec_succ]
  simp [Program.disj, Program.neg, Program.conj, Program.tag, Code.or, Code.neg, Code.and,
    Program.par, Program.k, Program.acc, conn, Sequent.Connectives.or]

theorem namedFold_scope (s g : V)
    (hs : ∀ i < len s, ∀ x r, g ≤ x → replace x r (nth s i) = nth s i) :
    ∀ k ≤ len s, ∀ x r, g ≤ x → replace x r (namedFold s k) = namedFold s k := by
  intro k
  induction k using paInd
  · unfold namedFold; arith_def
  case z => simp [zeroEq]
  case step k ih =>
    intro h x r hx
    have hk : k < len s := lt_iff_succ_le.mpr h
    rw [namedFold_succ]
    simp [Code.or, conn, Sequent.Connectives.or, ih hk.le x r hx, hs k hk x r hx]

private def rightRow : Program :=
  .neg (namedReaderP (.entry (.fst (.fst .arg)) (.snd .arg)) (.snd (.fst .arg)))

private def comparisonP : Program :=
  let data : Program := .fst .arg
  let k : Program := .snd .arg
  let left := namedReaderP (.call namedFoldP (.pair k (.fst data))) (.snd data)
  .iffCode left (.neg (namedBoxP rightRow k data))

private theorem comparison_truth {T : V → Prop} (cl : Clauses T) (od : OuterDisj T)
    (s e k : V) :
    T (comparisonP.eval ⟪⟪s,e⟫,k⟫) ↔
      (Dx (Dof T) (namedFold s k) e ↔ ∃ i < k, Dx (Dof T) (nth s i) e) := by
  let left := namedReaderP (.call namedFoldP (.pair (.snd .arg) (.fst (.fst .arg)))) (.snd (.fst .arg))
  let u := (⟪⟪s,e⟫,k⟫ : V)
  have hl := namedReaderP_sent (.call namedFoldP (.pair (.snd .arg) (.fst (.fst .arg)))) (.snd (.fst .arg)) u
  let rr := namedReaderP (.entry (.fst (.fst .arg)) (.snd .arg)) (.snd (.fst .arg))
  have rq (i : V) : rightRow.eval ⟪⟪s,e⟫,i⟫ = Code.neg (rr.eval ⟪⟪s,e⟫,i⟫) := by
    simp [rightRow, rr, Program.neg, Program.tag, Code.neg]
  have hrr (i : V) : Sent (rr.eval ⟪⟪s,e⟫,i⟫) :=
    namedReaderP_sent (.entry (.fst (.fst .arg)) (.snd .arg)) (.snd (.fst .arg)) _
  have hr (i : V) : Sent (rightRow.eval ⟪⟪s,e⟫,i⟫) := by
    rw [rq]
    exact sentNeg _ (hrr i)
  have hb := namedBox_sent rightRow k ⟪s,e⟫ (fun j _ => hr j)
  change T (comparisonP.eval u) ↔ _
  have he : comparisonP.eval u = iffCode (left.eval u) (Code.neg (namedBox rightRow k ⟪s,e⟫)) := by
    simp [comparisonP, left, u, Program.iffCode, Program.imp, Program.conj,
      Program.neg, Program.tag, Code.iffCode, Code.and, Code.neg,
      conn, Sequent.Connectives.iff, Sequent.Connectives.imp, namedBoxP_eval]
  rw [he, cl.toAtomBool.bicond hl (sentNeg _ hb), cl.neg _ hb,
    namedBox_truth cl od _ _ _ (fun j _ => hr j)]
  have negRow (i : V) : T (rightRow.eval ⟪⟪s,e⟫,i⟫) ↔ ¬Dx (Dof T) (nth s i) e := by
    rw [rq, cl.neg _ (hrr i)]
    unfold rr
    rw [namedReaderP_truth T]
    simp
  simp_rw [negRow]
  unfold u
  rw [namedReaderP_truth T]
  simp [namedFold]

/-- Internally many open disjuncts are interpreted using a trace of *closed*
comparison sentences. Only the closed chart uses the exact outer disjunction. -/
theorem namedFold_truth {T : V → Prop} (cl : Clauses T) (od : OuterDisj T)
    (ind : ThetaInduction T) (s e k : V) :
    Dx (Dof T) (namedFold s k) e ↔ ∃ i < k, Dx (Dof T) (nth s i) e := by
  let cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  apply (comparison_truth cl od s e k).mp
  apply namedProgramTrace ind
  · apply (comparison_truth cl od s e 0).mpr
    rw [namedFold_zero, Dx_neg cs]
    simp [zeroEq, Dx_eqn cs]
  · intro i _ hstep
    have hi := (comparison_truth cl od s e i).mp hstep
    apply (comparison_truth cl od s e (i+1)).mpr
    rw [namedFold_succ, Dx_or cs, hi]
    constructor
    · rintro (⟨j,hj,h⟩ | h)
      · exact ⟨j,lt_trans hj (by simp),h⟩
      · exact ⟨i,by simp,h⟩
    · rintro ⟨j,hj,h⟩
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hj | heq
      · exact Or.inl ⟨j,hj,h⟩
      · exact Or.inr (heq ▸ h)

end PropSnd.Reflection.OldKernel
