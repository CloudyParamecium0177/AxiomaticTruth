import PropSnd.NumeralRule.PositiveHistoryD3WitnessArithmetic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def d3AtZeroGraph : Semisentence ℒₒᵣ 3 :=
  binaryApp (.call (Internal.atProgram vectorNamedProvability) (.pair .zero .arg))

theorem d3AtZeroGraph_read (v : Fin 3 → V) :
    Semiformula.Evalbm V v d3AtZeroGraph ↔
      v 0 = Internal.atCode vectorNamedProvability 0 (v 1) (v 2) := by
  simp [d3AtZeroGraph]

private def zeroD3Body : Semisentence ℒₒᵣ 3 :=
  “q p K. !d3AtZeroGraph q K p → !(stage vectorNamedProvability 0) K p →
    !(stage vectorNamedProvability 0) K q”

open private replace_qf_zero map₂ from PropSnd.NumeralRule.Interpretation in
theorem vector_rankZero_D3_arithmetic (K p : V)
    (hp : Semiformula.Evalbm V ![K,p] (stage vectorNamedProvability 0)) :
    Semiformula.Evalbm V ![K,Internal.atCode vectorNamedProvability 0 K p] (stage vectorNamedProvability 0) := by
  let b := vectorNamedProvability
  let q := Internal.atCode b 0 K p
  have hq : q = qf 3 ![num K,num p] (stage b 0) := by
    unfold q Internal.atCode
    rw [Internal.template_zero,replace_qf_zero,map₂,sub_num,sub_variableTerm,if_pos rfl]
  have hs := vector_stageZero_positive_native K p hp
  rw [←hq] at hs
  obtain ⟨d,hd⟩ := hs
  exact (eval_stage b 0 K q).mpr
    ⟨Internal.sent_atCode b 0 K p,(vector_base_iff K q).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩⟩

theorem pa_vectorRankZeroD3 : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' zeroD3Body := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' zeroD3Body)
  simp [zeroD3Body]
  intro K p q hG hp
  have eG : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1] j)) = ![q,K,p] := by
    funext j; fin_cases j <;> rfl
  have eP : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3),#1] j)) = ![K,p] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,p,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3),#0] j)) = ![K,q] := by
    funext j; fin_cases j <;> rfl
  rw [eG,d3AtZeroGraph_read] at hG
  rw [eP] at hp
  rw [eQ]
  change q = _ at hG
  rw [hG]
  exact vector_rankZero_D3_arithmetic K p hp

end
end PropSnd.NumeralRule.PositiveHistory
