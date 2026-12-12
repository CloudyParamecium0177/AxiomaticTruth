import PropSnd.Hilbert.IteratedSelectorMatrix
import PropSnd.Witness.ContextSelector

namespace PropSnd.Hilbert.IteratedSelector
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert.Progression
open PropSnd.Witness PropSnd.Witness.ContextIteration PropSnd.Witness.ContextSelector
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private rowProg prm row_inst matrix_subst matrix_only matrix_truth from PropSnd.Hilbert.IteratedSelectorMatrix

private def valueStepP : Program :=
  .call (Program.byCode valueStep .arg .zero)
    (iterP (.fst Program.par) Program.k (.snd Program.par))

private noncomputable def orbitValues (C u b : V) :=
  Program.tab valueStepP b ⟪C,u⟫

private theorem orbitValues_nth (C u b i : V) (hi : i < b) :
    nth (orbitValues C u b) i = value (iter 0 C i u) := by
  unfold orbitValues
  rw [Program.tab_entry _ _ _ _ hi]
  simp [valueStepP, value, Program.par, Program.k]

/-- Uniform arithmetic selector with actual term witnesses, not a restricted
witness class. Input is the triple (C,u,d) and the sentence list. -/
def selectorP : Program :=
  let C := Program.fst (.fst .arg)
  let u := Program.fst (.snd (.fst .arg))
  let d := Program.snd (.snd (.fst .arg))
  let s := Program.snd .arg
  let b := Program.length s
  let e := Program.table valueStepP b (.pair C u)
  let g := memberGuardP (.varTerm .zero) e b
  let m := Program.call (MatrixFold.matrixCore (rowProg false))
    (.pair b (.pair C (.pair u (.pair d (.pair .zero s)))))
  .condEq b .zero (.neg (.eqn .zero .zero)) (.exQ .zero (.conj g m))

private theorem eval_exQ (v p : Program) (x : V) :
    (Program.exQ v p).eval x = Code.exQ (v.eval x) (p.eval x) := by
  simp only [Program.exQ, Code.exQ, Program.allQ, Program.tag, Code.allQ, interp_neg,
    Program.eval_plus, Program.eval_times, Program.eval_pair, Program.constant, Program.eval_zero,
    Program.eval_one, zero_add, one_add_one_eq_two, two_add_one_eq_three, three_add_one_eq_four]

private theorem eval_varZero (x : V) :
    (Program.varTerm .zero).eval x = variableTerm (0 : V) := by
  simp [Program.varTerm, Program.tag, variableTerm]

private theorem selector_eval (C u d s : V) :
    selectorP.eval ⟪⟪C,⟪u,d⟫⟫,s⟫ =
      if len s = 0 then Code.neg zeroEq else
      exQ 0 (Code.and (memberGuard (variableTerm 0) (orbitValues C u (len s)) (len s))
        (MatrixFold.matrix (rowProg false) (prm C u d 0 s) (len s))) := by
  unfold selectorP
  rw [Program.eval_condEq, Program.eval_zero, Program.eval_length,
    Program.eval_snd, Program.eval_arg, pi₂_pair]
  split
  · simp only [interp_neg, interp_eqn, Program.eval_zero, zeroEq]
  · rw [eval_exQ, interp_conj, eval_memberGuardP, eval_varZero]
    simp only [Program.eval_zero, Program.eval_length, Program.eval_snd, Program.eval_fst,
      Program.eval_arg, pi₁_pair, pi₂_pair, Program.eval_call, Program.eval_pair,
      Program.table, Program.loop, orbitValues, Program.tab, MatrixFold.matrix, prm]

attribute [irreducible] selectorP

private theorem selector_legal {C u d s : V} (hC : OnlyVariable 0 C) (hu : ClosedTerm u) (hs : SentSeq s) :
    Sent (selectorP.eval ⟪⟪C,⟪u,d⟫⟫,s⟫) := by
  rw [selector_eval C u d s]
  split
  · exact sentNeg _ sentZeroEq
  · apply sent_ex
    intro v r hv
    rw [sub_and, memberGuard_only _ _ v r hv, matrix_only C u d s hC hu hs v r hv]

end PropSnd.Hilbert.IteratedSelector
