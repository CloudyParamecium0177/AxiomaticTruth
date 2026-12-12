import PropSnd.NumeralRule.WitnessTupleCertificates
import PropSnd.NumeralRule.PositiveHistoryChoice

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.CountableWitness PropSnd.NumeralRule.WitnessTable
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

set_option allowUnsafeReducibility true
attribute [local irreducible] vectorNamedProvability Program.eval

private theorem selectedRow {T : V → Prop} (cl : Clauses T)
    (k b w v i : V)
    (hc : ¬ T (Internal.atCode vectorNamedProvability i (updateP.eval ⟪k,⟪b,v⟫⟫) w)) :
    T (replace 1 (num v) ((choiceRowsP vectorNamedProvability validFormula updateFormula).eval
      ⟪⟪k,⟪b,w⟫⟫,i+1⟫)) := by
  rw [choiceRows_eval_succ, truth_graphOmega cl]
  exact ⟨_,(updateFormula_read _ _ _ _).mpr rfl,hc⟩

/-- An actually realized choice table rules out exhaustion at the very first
rank of the literal history compiler, without treating any nonstandard index
as an external natural number. -/
theorem historySuccess_zero_of_standardConsistency {T : V → Prop}
    (cl : Clauses T) (ind : ThetaInduction T)
    (k b w big : V) (hbig : Nonstandard big)
    (hk : ∀ i < len k, Sent (nth k i)) (hw : Sent w)
    (hc : ∀ n : ℕ, ¬Level VBase n k w) :
    T (exQ 1 (historyMatrix vectorNamedProvability validFormula updateFormula k b w 0)) := by
  obtain ⟨v,hv,hs⟩ := realizeTable_vector cl ind k b w big hbig hk hw hc
  let base := vectorNamedProvability
  let q := ⟪k,⟪b,w⟫⟫
  let tab := Program.tab (choiceTabP base validFormula updateFormula) (0+2) q
  let mat := historyMatrix base validFormula updateFormula k b w 0
  have hM : Sent (exQ 1 mat) := sent_ex (historyMatrix_only base validFormula updateFormula k b w 0)
  apply (((wclauses_num_iff T).mpr cl).truth_exQ witnessClass_num hM).mpr
  refine ⟨num v,⟨v,rfl⟩,?_⟩
  have H0 : (0:V) < 0+2 := by
    simp
  have H1 : (1:V) < 0+2 := by
    simp
  have he : mat = Code.and (Code.and (eqn 0 0) (nth tab 0)) (nth tab 1) := by
    unfold mat
    rw [historyMatrix_eq]
    change choiceAndFold tab (0+2) = _
    rw [show (0:V)+2=0+1+1 by simp [one_add_one_eq_two],choiceAndFold_succ,choiceAndFold_succ,choiceAndFold_zero,zero_add]
  have h0 : Only 1 (nth tab 0) := by
    rw [show nth tab 0 = _ from Program.tab_entry _ _ _ _ H0,choiceTabP_eval]
    exact choiceRows_only base validFormula updateFormula k b w 0
  have h1 : Only 1 (nth tab 1) := by
    rw [show nth tab 1 = _ from Program.tab_entry _ _ _ _ H1,choiceTabP_eval]
    exact choiceRows_only base validFormula updateFormula k b w 1
  have s0 := sentInstance (sent_all h0) v
  have s1 := sentInstance (sent_all h1) v
  have t0 : T (replace 1 (num v) (nth tab 0)) := by
    rw [show nth tab 0 = _ from Program.tab_entry _ _ _ _ H0,choiceTabP_eval,choiceRows_valid cl]
    exact (validFormula_read k b v).mpr hv
  have t1 : T (replace 1 (num v) (nth tab 1)) := by
    rw [show nth tab 1 = _ from Program.tab_entry _ _ _ _ H1,choiceTabP_eval]
    have h := selectedRow cl k b w v 0
    rw [zero_add] at h
    exact h (fun hbad => hs 0 ((Internal.truth_atCode_standard cl base 0 (updateP.eval ⟪k,⟪b,v⟫⟫) w).mp (by simpa only [Nat.cast_zero] using hbad)))
  change T (replace 1 (num v) mat)
  rw [he,Code.sub_and,Code.sub_and,sub_eqn]
  have hEq : replaceTerm 1 (num v) (0:V) = 0 := by simp
  rw [hEq]
  change T (Code.and (Code.and zeroEq (replace 1 (num v) (nth tab 0))) (replace 1 (num v) (nth tab 1)))
  rw [cl.and _ _ (sentAnd _ _ sentZeroEq s0) s1,cl.and _ _ sentZeroEq s0]
  exact ⟨⟨cl.atomTrue,t0⟩,t1⟩

/-- No-stop as a statement about the actual arithmetized choice predicate.
The chosen maximal index is still model-internal. -/
theorem historyChoice_of_standardConsistency {T : V → Prop}
    (cl : Clauses T) (ind : ThetaInduction T)
    (s k b w p big : V) (hp : p ≤ s) (hbig : Nonstandard big)
    (hk : ∀ i < len k, Sent (nth k i)) (hw : Sent w)
    (hc : ∀ n : ℕ, ¬Level VBase n k w) :
    ∃ j v, Semiformula.Eval (expanded T) ![k,b,w,p,j,v] Empty.elim
      (historyChoice vectorNamedProvability validFormula updateFormula) := by
  exact (historyChoice_exists_iff cl ind vectorNamedProvability validFormula updateFormula s k b w p hp).mpr
    ⟨0,zero_le _,historySuccess_zero_of_standardConsistency cl ind k b w big hbig hk hw hc⟩

end PropSnd.NumeralRule.PositiveHistory
