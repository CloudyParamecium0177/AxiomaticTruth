import PropSnd.Hilbert.ProgressionPowers
import PropSnd.Hilbert.ProgressionRows

namespace PropSnd.Hilbert.IteratedSelector
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert.Progression PropSnd.Witness.ContextIteration
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def iterP (C n t : Program) : Program :=
  .call iterateCore (.pair n (.pair t (.pair .zero C)))

@[simp] theorem iterP_eval (C n t : Program) (x : V) :
    (iterP C n t).eval x = iter 0 (C.eval x) (n.eval x) (t.eval x) := rfl

noncomputable def markerAt (C u d j : V) : V :=
  eqn (iter 0 C j u) (iter 0 C d u)

noncomputable def inputAt (C u d j t : V) : V :=
  eqn (iter 0 C j t) (iter 0 C d u)

private def markP (C u d j : Program) : Program :=
  .eqn (iterP C j u) (iterP C d u)

private def inpP (C u d j t : Program) : Program :=
  .eqn (iterP C j t) (iterP C d u)

private def rowListP : Program :=
  let C := Program.fst Program.par
  let u := Program.fst (.snd Program.par)
  let d := Program.fst (.snd (.snd Program.par))
  let i := Program.fst (.snd (.snd (.snd Program.par)))
  let n := Program.snd (.snd (.snd (.snd Program.par)))
  let j := Program.k
  let l := Program.minus j n
  .condEq (.minus (.plus j .one) n) .zero
    (.imp (inpP C u d j (.varTerm .zero)) (markP C u d (.plus j i)))
    (.imp (markP C u d (.plus l i)) (inpP C u d l (.varTerm .zero)))

/-- The two directions of the row equivalences, stored as successive
blocks rather than adjacent. Both blocks form one left-associated conjunction. -/
noncomputable def rowList (C u d i n : V) : V :=
  Program.tab rowListP (n+n) ⟪C,⟪u,⟪d,⟪i,n⟫⟫⟫⟫

@[simp] theorem rowList_len (C u d i n : V) : len (rowList C u d i n) = n+n := Program.len_tab ..

theorem rowList_nth (C u d i n j : V) (hj : j < n+n) :
    nth (rowList C u d i n) j =
      if j < n then imp (inputAt C u d j (variableTerm 0)) (markerAt C u d (j+i))
      else imp (markerAt C u d (j-n+i)) (inputAt C u d (j-n) (variableTerm 0)) := by
  unfold rowList
  rw [Program.tab_entry _ _ _ _ hj]
  simp [rowListP, inpP, markP, inputAt, markerAt, Program.varTerm, variableTerm,
    Program.par, Program.k, Program.tag]
  simp only [succ_le_iff_lt]

open private four_inj lt_succT lt_addL lt_addR lt_mulL lt_mulR from PropSnd.Hilbert.ClosedSubst
private theorem avoids_fixed {t : V} (x v r : V) (ht : replaceTerm x r t = t) (f : V) :
    x = v ∨ replaceTerm x r f = f →
    replaceTerm x r (replaceTerm v t f) = replaceTerm v t f := by
  apply paStrong (P := fun f : V => x = v ∨ replaceTerm x r f = f →
    replaceTerm x r (replaceTerm v t f) = replaceTerm v t f)
  · arith_def
  intro f ih h
  rcases termCases f with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp
  · by_cases e : y = v
    · subst e; simp only [sub_variableTerm, if_true]; exact ht
    · rw [sub_variableTerm, if_neg e]
      rcases h with rfl | h
      · simp [e]
      · exact h
  · rw [sub_succ] at h
    simp only [succ, add_left_inj, four_inj] at h
    simp only [sub_succ, ih u (lt_succT u) h]
  · rw [Code.sub_add] at h
    simp only [Code.add, add_left_inj, four_inj, pair_ext_iff] at h
    simp only [Code.sub_add, ih u (lt_addL u w) (h.imp_right And.left),
      ih w (lt_addR u w) (h.imp_right And.right)]
  · rw [Code.sub_mul] at h
    simp only [Code.mul, add_left_inj, four_inj, pair_ext_iff] at h
    simp only [Code.sub_mul, ih u (lt_mulL u w) (h.imp_right And.left),
      ih w (lt_mulR u w) (h.imp_right And.right)]

theorem iter_only_zero (C : V) (hC : OnlyVariable 0 C) (n : V) :
    OnlyZero (iter 0 C n (variableTerm 0)) := by
  intro v r hv
  induction n using paInd
  · arith_def
  case z => simp [Ne.symm hv]
  case step n ih =>
    rw [iter_succ]
    exact avoids_fixed v 0 r ih C (.inr (hC v r hv))

theorem rowList_rows (C u d i n : V) (hC : OnlyVariable 0 C) (hu : ClosedTerm u) :
    Rows (rowList C u d i n) := by
  have iterClosed (j : V) : OnlyZero (iter 0 C j u) :=
    fun v r _ => (closed_iter _ _ _ hC hu j) v r
  intro j hj
  rw [rowList_len] at hj
  rw [rowList_nth _ _ _ _ _ _ hj]
  split
  · exact ⟨_,_,_,_,iter_only_zero C hC j,iterClosed _,iterClosed _,iterClosed _,rfl⟩
  · exact ⟨_,_,_,_,iterClosed _,iterClosed _,iter_only_zero C hC (j-n),iterClosed _,rfl⟩

noncomputable def rowCode (C u d i n t : V) : V :=
  replace 0 t (fold (rowList C u d i n) (n+n))

theorem row_regular {T : V → Prop} {C u d i n t : V}
    (hC : OnlyVariable 0 C) (hu : ClosedTerm u)
    (g : GoodAt T (value (iter 0 C i u))) (ht : ClosedTerm t) (hv : value t = value (iter 0 C i u)) :
    T (rowCode C u d i n t) ↔ T (rowCode C u d i n (iter 0 C i u)) := by
  simpa only [rowCode, rowList_len] using
    (GoodAt.transfer g ht (closed_iter _ _ _ hC hu i) hv rfl (rowList_rows C u d i n hC hu))

theorem input_iter (C u d i j : V) :
    inputAt C u d j (iter 0 C i u) = markerAt C u d (j+i) := by
  simp [inputAt, markerAt, iter_iter]

theorem row_inst_nth (C u d i n j t : V) (hj : j < n+n)
    (hC : OnlyVariable 0 C) (hu : ClosedTerm u) :
    nth (instList (rowList C u d i n) t) j =
      if j < n then imp (inputAt C u d j t) (markerAt C u d (j+i))
      else imp (markerAt C u d (j-n+i)) (inputAt C u d (j-n) t) := by
  have hr (j : V) := (closed_iter _ _ _ hC hu j) 0 t
  rw [instList_nth _ _ _ (by simpa using hj), rowList_nth _ _ _ _ _ _ hj]
  split <;> simp [inputAt, markerAt, replace_iter_variable, hr]

theorem row_closed (C u d i n : V) (hC : OnlyVariable 0 C) (hu : ClosedTerm u)
    {t : V} (ht : ClosedTerm t) : Sent (rowCode C u d i n t) := by
  unfold rowCode
  rw [← fold_replace _ _ _ (by simp)]
  apply fold_sent (instList_sent (rowList_rows _ _ _ _ _ hC hu) ht)
  simp

theorem diagonal_provable (C u d i n : V) (hC : OnlyVariable 0 C) (hu : ClosedTerm u) :
    HPr (0 : V) (rowCode C u d i n (iter 0 C i u)) := by
  unfold rowCode
  rw [← fold_replace _ _ _ (by simp)]
  apply fold_from (instList_sent (rowList_rows _ _ _ _ _ hC hu) (closed_iter _ _ _ hC hu _))
  · intro j hj
    simp only [instList_len, rowList_len] at hj
    rw [row_inst_nth _ _ _ _ _ _ _ hj hC hu]
    split <;> simp only [input_iter]
    all_goals
      apply HRules.identity
      exact Standard.sent_eqn (closed_iter _ _ _ hC hu _) (closed_iter _ _ _ hC hu _)
  · simp

theorem diagonal_true {T : V → Prop} (ps : SndH T) {C u d i n t : V}
    (hC : OnlyVariable 0 C) (hu : ClosedTerm u)
    (g : GoodAt T (value (iter 0 C i u))) (ht : ClosedTerm t) (hv : value t = value (iter 0 C i u)) :
    T (rowCode C u d i n t) :=
  (row_regular hC hu g ht hv).mpr
    (ps _ (row_closed _ _ _ _ _ hC hu (closed_iter _ _ _ hC hu _)) (diagonal_provable _ _ _ _ _ hC hu))

end PropSnd.Hilbert.IteratedSelector
