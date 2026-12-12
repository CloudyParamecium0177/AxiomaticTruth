
import PropSnd.NumeralRule.PositiveHistoryQueryBound
import PropSnd.NumeralRule.PositiveHistorySourceAtom
import PropSnd.Reflection.OldNamedDisjunction
import PropSnd.NumeralRule.WitnessTable
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness PropSnd.Reflection
open PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic
open Code
open private unaryDx from PropSnd.NumeralRule.PositiveHistorySourceAtom
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def conjChartRow : Program :=
  namedReaderP (.entry (.fst (.fst .arg)) (.snd .arg)) (.snd (.fst .arg))

private def conjCompareP : Program :=
  let data : Program := .fst .arg
  let k : Program := .snd .arg
  let left := namedReaderP (.call choiceAndFoldP (.pair k (.fst data))) (.snd data)
  .iffCode left (namedBoxP conjChartRow k data)

private theorem conjCompare_truth {U : V → Prop} (cl : Clauses U) (od : OuterDisj U) (s e k : V) :
    U (conjCompareP.eval ⟪⟪s,e⟫,k⟫) ↔
      (Dx (Dof U) (choiceAndFold s k) e ↔ ∀ i < k, Dx (Dof U) (nth s i) e) := by
  let left := namedReaderP (.call choiceAndFoldP (.pair (.snd .arg) (.fst (.fst .arg)))) (.snd (.fst .arg))
  let u := (⟪⟪s,e⟫,k⟫ : V)
  have hl := namedReaderP_sent (.call choiceAndFoldP (.pair (.snd .arg) (.fst (.fst .arg)))) (.snd (.fst .arg)) u
  have hr (i : V) : Sent (conjChartRow.eval ⟪⟪s,e⟫,i⟫) := namedReaderP_sent _ _ _
  have hb := namedBox_sent conjChartRow k ⟪s,e⟫ (fun j _ => hr j)
  change U (conjCompareP.eval u) ↔ _
  have he : conjCompareP.eval u = iffCode (left.eval u) (namedBox conjChartRow k ⟪s,e⟫) := by
    simp [conjCompareP,left,u,Program.iffCode,Program.imp,Program.conj,Program.neg,Program.tag,
      Code.iffCode,Code.and,Code.neg,conn,Sequent.Connectives.iff,Sequent.Connectives.imp,namedBoxP_eval]
  rw [he,cl.toAtomBool.bicond hl hb,namedBox_truth cl od _ _ _ (fun j _ => hr j)]
  have chartRow (i : V) : U (conjChartRow.eval ⟪⟪s,e⟫,i⟫) ↔ Dx (Dof U) (nth s i) e := by
    rw [conjChartRow,namedReaderP_truth U]
    simp
  simp_rw [chartRow]
  unfold u
  rw [namedReaderP_truth U]
  simp [choiceAndFold]

theorem choiceAndFold_truth {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (s e k : V) :
    Dx (Dof U) (choiceAndFold s k) e ↔ ∀ i < k, Dx (Dof U) (nth s i) e := by
  let cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
  have od := exactDisjunctionH cl (propRefH_of_induction cl θ).sndH
  apply (conjCompare_truth cl od s e k).mp
  apply namedProgramTrace θ
  · apply (conjCompare_truth cl od s e 0).mpr
    simp [choiceAndFold_zero,Dx_eqn cs]
  · intro n _ h
    have hn := (conjCompare_truth cl od s e n).mp h
    apply (conjCompare_truth cl od s e (n+1)).mpr
    rw [choiceAndFold_succ,Dx_and cs,hn]
    constructor
    · intro H i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi' | rfl
      · exact H.1 i hi'
      · exact H.2
    · intro H
      exact ⟨fun i hi => H i (hi.trans (lt_add_one _)),H n (lt_add_one _)⟩

theorem historyMatrix_validRow {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (k b w j v : V) (H : U (replace 1 (num v) (historyMatrix base valid ext k b w j))) :
    Semiformula.Evalbm V ![k,b,v] valid := by
  have DX := (unaryDx cl θ 1 _ 0 v (historyMatrix_only base valid ext k b w j)).mpr H
  rw [historyMatrix_eq] at DX
  have hz : (0:V) < j+2 := pos_iff_one_le.mpr (le_trans (by simp : (1:V) ≤ 2) le_add_self)
  have h := (choiceAndFold_truth cl θ _ _ _).mp DX 0 hz
  rw [Program.tab_entry _ _ _ _ hz,choiceTabP_eval] at h
  exact (choiceRows_valid cl base valid ext k b w v).mp
    ((unaryDx cl θ 1 _ 0 v (choiceRows_only base valid ext k b w 0)).mp h)

theorem historyMatrix_rows {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (k b w j v : V) :
    U (replace 1 (num v) (historyMatrix base valid ext k b w j)) ↔
      ∀ i < j+2, U (replace 1 (num v) ((choiceRowsP base valid ext).eval ⟪⟪k,⟪b,w⟫⟫,i⟫)) := by
  rw [← unaryDx cl θ 1 _ 0 v (historyMatrix_only base valid ext k b w j),historyMatrix_eq,
    choiceAndFold_truth cl θ]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  rw [Program.tab_entry _ _ _ _ hi,choiceTabP_eval,
    unaryDx cl θ 1 _ 0 v (choiceRows_only base valid ext k b w i)]

open PropSnd.NumeralRule.WitnessTable

theorem historyMatrix_truth {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (k b w j v : V) :
    U (replace 1 (num v) (historyMatrix base validFormula updateFormula k b w j)) ↔
      validP.eval ⟪k,⟪b,v⟫⟫ = 1 ∧
      ∀ i ≤ j, ¬U (Internal.atCode base i (updateP.eval ⟪k,⟪b,v⟫⟫) w) := by
  rw [historyMatrix_rows cl θ]
  have z : (0:V) < j+2 := pos_iff_one_le.mpr (le_trans (by simp : (1:V) ≤ 2) le_add_self)
  have bound (i : V) : i+1 < j+2 ↔ i ≤ j := by
    rw [show j+2=(j+1)+1 by rw [add_assoc,one_add_one_eq_two],
      add_lt_add_iff_right,lt_succ_iff_le]
  have a (i : V) :
      U (replace 1 (num v) ((choiceRowsP base validFormula updateFormula).eval ⟪⟪k,⟪b,w⟫⟫,i+1⟫)) ↔
      ¬U (Internal.atCode base i (updateP.eval ⟪k,⟪b,v⟫⟫) w) := by
    rw [choiceRows_eval_succ,truth_graphOmega cl]
    simp [updateFormula_read]
  have b0 := (choiceRows_valid cl base validFormula updateFormula k b w v).trans (validFormula_read k b v)
  constructor
  · intro H
    exact ⟨b0.mp (H 0 z),fun i hi => (a i).mp (H (i+1) ((bound i).mpr hi))⟩
  · rintro ⟨h0,hi⟩ i hj
    rcases zero_or_succ i with rfl | ⟨r,rfl⟩
    · exact b0.mpr h0
    · exact (a r).mpr (hi r ((bound r).mp hj))

end PropSnd.NumeralRule.PositiveHistory
