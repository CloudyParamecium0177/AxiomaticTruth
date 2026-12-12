import PropSnd.NumeralRule.PositiveHistoryD3WitnessArithmetic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section

def d3InheritedTransfer : Sentence ℒₒᵣ :=
  “∀ i K p u q c, !d3AtGraph u i K p → !d3AtSuccGraph q i K p →
    !vectorImpGraph c u q → (!sentenceDef q ∧ !vectorNamedProvability K c)”

theorem pa_d3InheritedTransfer : (𝗣𝗔 : ArithmeticTheory) ⊢ d3InheritedTransfer := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] d3InheritedTransfer
  simp [d3InheritedTransfer]
  intro i K p u q c hu hq hc
  have eu : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,q,u,p,K,i] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 6),#5,#4,#3] j)) = ![u,i,K,p] := by
    funext j; fin_cases j <;> rfl
  have eq : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,q,u,p,K,i] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 6),#5,#4,#3] j)) = ![q,i,K,p] := by
    funext j; fin_cases j <;> rfl
  have ec : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,q,u,p,K,i] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 6),#2,#1] j)) = ![c,u,q] := by
    funext j; fin_cases j <;> rfl
  have eo : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,q,u,p,K,i] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 6),#0] j)) = ![K,c] := by
    funext j; fin_cases j <;> rfl
  rw [eu,d3AtGraph_read] at hu
  rw [eq,d3AtSuccGraph_read] at hq
  rw [ec,vectorImpGraph_read] at hc
  rw [eo]
  change u = _ at hu
  change q = _ at hq
  change c = _ at hc
  rw [hc,hu,hq]
  exact ⟨Internal.sent_atCode vectorNamedProvability (i+1) K p,
    vector_positive_inherited_terminal i K p⟩

end
end PropSnd.NumeralRule.PositiveHistory
