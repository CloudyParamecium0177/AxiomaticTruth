import PropSnd.NumeralRule.PositiveHistoryD3GroundTransfer
import PropSnd.NumeralRule.PositiveHistoryD3InheritedArithmetic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section

def d3WitnessTotal : Sentence ℒₒᵣ :=
  “∀ i K p q m, !d3AtSuccGraph q i K p → !(Internal.terminal vectorNamedProvability) K p m →
    ∃ n, !d3WitnessGraph n i K m ∧ !(Internal.terminal vectorNamedProvability) K q n”

open private eval_terminal from PropSnd.NumeralRule.Interpretation in
open private vector_positive_fresh_terminal from PropSnd.NumeralRule.PositiveHistoryPositiveSuccessor in
theorem pa_d3WitnessTotal : (𝗣𝗔 : ArithmeticTheory) ⊢ d3WitnessTotal := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] d3WitnessTotal
  simp [d3WitnessTotal]
  intro i K p q m hQ hT
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![m,q,p,K,i] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 5),#4,#3,#2] j)) = ![q,i,K,p] := by
    funext j; fin_cases j <;> rfl
  have eT : (fun j => FirstOrder.Semiterm.val (standardModel M) ![m,q,p,K,i] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 5),#2,#0] j)) = ![K,p,m] := by
    funext j; fin_cases j <;> rfl
  rw [eQ,d3AtSuccGraph_read] at hQ
  rw [eT] at hT
  let n := rejectReabstract (positiveInstanceMatrix m (Internal.template vectorNamedProvability i K))
  refine ⟨n,?_,?_⟩
  · have e : (fun j => FirstOrder.Semiterm.val (standardModel M) ![n,m,q,p,K,i] Empty.elim
        (![ (#0 : ClosedSemiterm ℒₒᵣ 6),#5,#4,#1] j)) = ![n,i,K,m] := by
      funext j; fin_cases j <;> rfl
    rw [e,d3WitnessGraph_read]
    rfl
  · have e : (fun j => FirstOrder.Semiterm.val (standardModel M) ![n,m,q,p,K,i] Empty.elim
        (![ (#4 : ClosedSemiterm ℒₒᵣ 6),#2,#0] j)) = ![K,q,n] := by
      funext j; fin_cases j <;> rfl
    rw [e,eval_terminal]
    change q = _ at hQ
    rw [hQ]
    exact ⟨Internal.sent_atCode vectorNamedProvability (i+1) K p,
      positiveInstanceMatrix_wrapped (Internal.only_template vectorNamedProvability K i) m,
      vector_positive_fresh_terminal i K p m hT⟩

def d3InputLookup : Sentence ℒₒᵣ :=
  “∀ i K m n v, !d3WitnessGraph n i K m → !Internal.inRange n v →
    ∃ u q c, !Internal.inRange m u ∧ !d3AtGraph q i K u ∧
      !vectorImpGraph c q v ∧ !sentenceDef v ∧ !vectorNamedProvability K c”

open private eval_range from PropSnd.NumeralRule.Interpretation in
open private d3GroundTransfer_model from PropSnd.NumeralRule.PositiveHistoryD3GroundTransfer in
set_option maxHeartbeats 1600000 in
theorem pa_d3InputLookup : (𝗣𝗔 : ArithmeticTheory) ⊢ d3InputLookup := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] d3InputLookup
  simp [d3InputLookup]
  intro i K m n v hN hV
  have eN : (fun j => FirstOrder.Semiterm.val (standardModel M) ![v,n,m,K,i] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 5),#4,#3,#2] j)) = ![n,i,K,m] := by
    funext j; fin_cases j <;> rfl
  have eV : (fun j => FirstOrder.Semiterm.val (standardModel M) ![v,n,m,K,i] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 5),#0] j)) = ![n,v] := by
    funext j; fin_cases j <;> rfl
  rw [eN,d3WitnessGraph_read] at hN
  rw [eV,eval_range] at hV
  change n = _ at hN
  obtain ⟨x,hx⟩ := hV
  let u := replace 0 (num x) m
  let q := Internal.atCode vectorNamedProvability i K u
  let c := Code.imp q v
  have hl : Sent v ∧ VBase K c := by
    rw [show c = Code.imp q v from rfl,hx,hN]
    exact d3GroundTransfer_model i K m x
  have eU : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,q,u,v,n,m,K,i] Empty.elim
      (![ (#5 : ClosedSemiterm ℒₒᵣ 8),#2] j)) = ![m,u] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,q,u,v,n,m,K,i] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 8),#7,#6,#2] j)) = ![q,i,K,u] := by
    funext j; fin_cases j <;> rfl
  have eC : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,q,u,v,n,m,K,i] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 8),#1,#3] j)) = ![c,q,v] := by
    funext j; fin_cases j <;> rfl
  have eB : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,q,u,v,n,m,K,i] Empty.elim
      (![ (#6 : ClosedSemiterm ℒₒᵣ 8),#0] j)) = ![K,c] := by
    funext j; fin_cases j <;> rfl
  refine ⟨u,q,c,?_,?_,?_,hl.1,?_⟩
  · rw [eU,eval_range]; exact ⟨x,rfl⟩
  · rw [eQ,d3AtGraph_read]
    rfl
  · rw [eC,vectorImpGraph_read]
    rfl
  · rw [eB]
    exact (vectorNamedProvability_exact ![K,c]).mpr ((vector_base_iff K c).mp hl.2)

end
end PropSnd.NumeralRule.PositiveHistory
