import PropSnd.Hilbert.ProgressionForward

namespace PropSnd.Hilbert.Progression
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def markerAt (h k d j : V) : V :=
  eqn (num (h+k*j)) (num (h+k*d))

noncomputable def inputAt (h k d j t : V) : V :=
  eqn (shift (k*j) t) (num (h+k*d))

private def markP (h k d j : Program) : Program :=
  .eqn (.num (.plus h (.times k j))) (.num (.plus h (.times k d)))

private def inpP (h k d j t : Program) : Program :=
  .eqn (.shift (.times k j) t) (.num (.plus h (.times k d)))

private def rowListP : Program :=
  let h := Program.fst Program.par
  let k := Program.fst (.snd Program.par)
  let d := Program.fst (.snd (.snd Program.par))
  let i := Program.fst (.snd (.snd (.snd Program.par)))
  let n := Program.snd (.snd (.snd (.snd Program.par)))
  let j := Program.k
  let l := Program.minus j n
  .condEq (.minus (.plus j .one) n) .zero
    (.imp (inpP h k d j (.varTerm .zero)) (markP h k d (.plus j i)))
    (.imp (markP h k d (.plus l i)) (inpP h k d l (.varTerm .zero)))

/-- The two directions of the row equivalences, stored as successive
blocks rather than adjacent. Both blocks form one left-associated conjunction. -/
noncomputable def rowList (h k d i n : V) : V :=
  Program.tab rowListP (n+n) ⟪h,⟪k,⟪d,⟪i,n⟫⟫⟫⟫

@[simp] theorem rowList_len (h k d i n : V) : len (rowList h k d i n) = n+n := Program.len_tab ..

theorem rowList_nth (h k d i n j : V) (hj : j < n+n) :
    nth (rowList h k d i n) j =
      if j < n then imp (inputAt h k d j (variableTerm 0)) (markerAt h k d (j+i))
      else imp (markerAt h k d (j-n+i)) (inputAt h k d (j-n) (variableTerm 0)) := by
  unfold rowList
  rw [Program.tab_entry _ _ _ _ hj]
  simp [rowListP, inpP, markP, inputAt, markerAt, Program.varTerm, variableTerm,
    Program.par, Program.k, Program.tag]
  simp only [succ_le_iff_lt]

theorem rowList_rows (h k d i n : V) : Rows (rowList h k d i n) := by
  have numOnly (a : V) : OnlyZero (num a) := fun _ _ _ => sub_num _ _ _
  have tOnly (j : V) : OnlyZero (shift (k*j) (variableTerm 0)) := by
    intro v r hv
    rw [sub_shift, sub_variableTerm, if_neg (Ne.symm hv)]
  intro j hj
  rw [rowList_len] at hj
  rw [rowList_nth _ _ _ _ _ _ hj]
  split
  · exact ⟨_,_,_,_,tOnly j,numOnly _,numOnly _,numOnly _,rfl⟩
  · exact ⟨_,_,_,_,numOnly _,numOnly _,tOnly (j-n),numOnly _,rfl⟩

noncomputable def rowCode (h k d i n t : V) : V :=
  replace 0 t (fold (rowList h k d i n) (n+n))

theorem row_regular {T : V → Prop} {h k d i n t : V}
    (g : GoodAt T (h+k*i)) (ht : ClosedTerm t) (hv : value t = h+k*i) :
    T (rowCode h k d i n t) ↔ T (rowCode h k d i n (num (h+k*i))) := by
  simpa [rowCode] using g t (rowList h k d i n) ht hv (rowList_rows h k d i n)

theorem input_num (h k d i j : V) :
    inputAt h k d j (num (h+k*i)) = markerAt h k d (j+i) := by
  simp [inputAt, markerAt, shift_numeral, mul_add, add_assoc, add_comm]

theorem row_inst_nth (h k d i n j t : V) (hj : j < n+n) :
    nth (instList (rowList h k d i n) t) j =
      if j < n then imp (inputAt h k d j t) (markerAt h k d (j+i))
      else imp (markerAt h k d (j-n+i)) (inputAt h k d (j-n) t) := by
  rw [instList_nth _ _ _ (by simpa using hj), rowList_nth _ _ _ _ _ _ hj]
  split <;> simp [inputAt, markerAt]

theorem fold_from {s Γ : V} (hs : SentSeq s) (hp : ∀ i < len s, HPr Γ (nth s i))
    (n : V) : n ≤ len s → HPr Γ (fold s n) := by
  induction n using paInd
  · arith_def
  case z => intro _; simpa [top] using HRules.identity (Γ := Γ) zeroEq sentZeroEq
  case step n ih =>
    intro hn
    have h : n < len s := (lt_succ_iff_le.mpr le_rfl).trans_le hn
    rw [fold_succ]
    split
    · exact hp n h
    · exact HRules.conjoin _ _ (ih h.le) (hp n h) (fold_sent hs n h.le) (hs n h)

theorem diagonal_closed (h k d i n : V) :
    Sent (rowCode h k d i n (num (h+k*i))) := by
  unfold rowCode
  rw [← fold_replace _ _ _ (by simp)]
  apply fold_sent (instList_sent (rowList_rows h k d i n) (num_closed _))
  simp

theorem diagonal_provable (h k d i n : V) : HPr (0 : V) (rowCode h k d i n (num (h+k*i))) := by
  unfold rowCode
  rw [← fold_replace _ _ _ (by simp)]
  apply fold_from (instList_sent (rowList_rows h k d i n) (num_closed _))
  · intro j hj
    simp only [instList_len, rowList_len] at hj
    rw [row_inst_nth _ _ _ _ _ _ _ hj]
    split <;> simp only [input_num]
    all_goals
      apply HRules.identity
      exact Standard.sent_eqn (num_closed _) (num_closed _)
  · simp

theorem diagonal_true {T : V → Prop} (ps : SndH T) {h k d i n t : V}
    (g : GoodAt T (h+k*i)) (ht : ClosedTerm t) (hv : value t = h+k*i) :
    T (rowCode h k d i n t) :=
  (row_regular g ht hv).mpr (ps _ (diagonal_closed h k d i n) (diagonal_provable h k d i n))

end PropSnd.Hilbert.Progression
