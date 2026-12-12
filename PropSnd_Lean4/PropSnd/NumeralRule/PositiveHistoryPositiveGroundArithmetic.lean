import PropSnd.NumeralRule.PositiveHistoryPositiveGround

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance positiveGroundArithDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne

/-- Arithmetic compiler of the grounds of the dynamic positive matrix.
Input is ⟪i,⟪K,⟪m,x⟫⟫⟫; the consequent is literal replacement in
the very matrix selected in the source successor. -/
def positiveGroundProgram : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let m := Program.fst (.snd (.snd .arg))
  let x := Program.snd (.snd (.snd .arg))
  let P := Program.call (Internal.templateProgram vectorNamedProvability) (.pair i K)
  let G := qfP 3 ![Program.varTerm .zero,Program.num m,Program.varTerm .one] instanceGraph
  let B := Program.allQ .zero (Program.imp G P)
  let u := Program.replace .zero (.num x) m
  Program.imp (Program.replace .zero (.num u) P) (Program.replace .one (.num x) B)

theorem positiveGroundProgram_exact (i K m x : V) :
    positiveGroundProgram.eval ⟪i,⟪K,⟪m,x⟫⟫⟫ =
      imp (replace 0 (num (replace 0 (num x) m)) (Internal.template vectorNamedProvability i K))
        (replace 1 (num x) (positiveInstanceMatrix m
          (Internal.template vectorNamedProvability i K))) := by
  have e : (fun j : Fin 3 =>
      (![Program.varTerm .zero,Program.num (.fst (.snd (.snd .arg))),Program.varTerm .one] j).eval
         (⟪i,⟪K,⟪m,x⟫⟫⟫ : V)) = ![variableTerm 0,num m,variableTerm 1] := by
    funext j
    fin_cases j <;> simp
  simp [positiveGroundProgram,Program.imp,Code.imp,eval_qfP,e,Internal.template,positiveInstanceMatrix]
  rfl

def positiveGroundChecked : Sentence ℒₒᵣ :=
  “∀ i K m x c q a s, !pairDef c m x → !pairDef q K c → !pairDef a i q →
    !positiveGroundProgram.graph s a → !vectorNamedProvability K s”

set_option maxHeartbeats 1800000 in
theorem pa_positiveGroundChecked : (𝗣𝗔 : ArithmeticTheory) ⊢ positiveGroundChecked := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] positiveGroundChecked
  simp [positiveGroundChecked]
  intro i K m x c q a s Hc Hq Ha Hs
  have es : (fun j => FirstOrder.Semiterm.val (standardModel M) ![s,a,q,c,x,m,K,i] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 8),#1] j)) = ![s,a] := by
    funext j; fin_cases j <;> rfl
  have ev : (fun j => FirstOrder.Semiterm.val (standardModel M) ![s,a,q,c,x,m,K,i] Empty.elim
      (![ (#6 : ClosedSemiterm ℒₒᵣ 8),#0] j)) = ![K,s] := by
    funext j; fin_cases j <;> rfl
  rw [es] at Hs
  rw [ev]
  have hh : s = positiveGroundProgram.eval ⟪i,⟪K,⟪m,x⟫⟫⟫ := by
    simpa [(Program.impl (V:=M) positiveGroundProgram).spec.iff,Ha,Hq,Hc] using Hs
  rw [hh,positiveGroundProgram_exact]
  obtain ⟨d,hd⟩ := positiveGround_native m x _ (Internal.only_template vectorNamedProvability K i)
  exact (vectorNamedProvability_exact ![K,_]).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩

end
end PropSnd.NumeralRule.PositiveHistory
