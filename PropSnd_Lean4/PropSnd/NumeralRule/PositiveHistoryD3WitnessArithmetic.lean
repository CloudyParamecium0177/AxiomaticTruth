import PropSnd.NumeralRule.PositiveHistoryPositiveSuccessor
import PropSnd.NumeralRule.PositiveHistoryOpenConsequenceInduction

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def d3WitnessProgram : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let m := Program.snd (.snd .arg)
  let P := Program.call (Internal.templateProgram vectorNamedProvability) (.pair i K)
  let G := qfP 3 ![Program.varTerm .zero,Program.num m,Program.varTerm .one] instanceGraph
  let B := Program.allQ .zero (Program.imp G P)
  Program.allQ .one (.imp (.eqn (.varTerm .zero) (.varTerm .one)) B)

theorem d3WitnessProgram_exact (i K m : V) :
    d3WitnessProgram.eval ⟪i,⟪K,m⟫⟫ =
      rejectReabstract (positiveInstanceMatrix m (Internal.template vectorNamedProvability i K)) := by
  have e : (fun j : Fin 3 =>
      (![Program.varTerm .zero,Program.num (.snd (.snd .arg)),Program.varTerm .one] j).eval
         (⟪i,⟪K,m⟫⟫ : V)) = ![variableTerm 0,num m,variableTerm 1] := by
    funext j; fin_cases j <;> simp
  simp [d3WitnessProgram,Program.imp,Code.imp,eval_qfP,e,Internal.template,
    rejectReabstract,positiveInstanceMatrix]
  rfl

def d3WitnessGraph : Semisentence ℒₒᵣ 4 := ternaryApp d3WitnessProgram

theorem d3WitnessGraph_read (v : Fin 4 → V) :
    Semiformula.Evalbm V v d3WitnessGraph ↔
      v 0 = rejectReabstract (positiveInstanceMatrix (v 3)
        (Internal.template vectorNamedProvability (v 1) (v 2))) := by
  simp [d3WitnessGraph,d3WitnessProgram_exact]

def d3AtGraph : Semisentence ℒₒᵣ 4 := ternaryApp (Internal.atProgram vectorNamedProvability)

theorem d3AtGraph_read (v : Fin 4 → V) :
    Semiformula.Evalbm V v d3AtGraph ↔
      v 0 = Internal.atCode vectorNamedProvability (v 1) (v 2) (v 3) := by
  simp [d3AtGraph]

def d3AtSuccGraph : Semisentence ℒₒᵣ 4 :=
  ternaryApp (.call (Internal.atProgram vectorNamedProvability) (.pair (.plus (.fst .arg) .one) (.snd .arg)))

theorem d3AtSuccGraph_read (v : Fin 4 → V) :
    Semiformula.Evalbm V v d3AtSuccGraph ↔
      v 0 = Internal.atCode vectorNamedProvability (v 1 + 1) (v 2) (v 3) := by
  simp [d3AtSuccGraph]

def d3WitnessTerminalTransfer : Sentence ℒₒᵣ :=
  “∀ i K p m n q, !(Internal.terminal vectorNamedProvability) K p m →
    !d3WitnessGraph n i K m → !d3AtSuccGraph q i K p →
    !(Internal.terminal vectorNamedProvability) K q n”

open private eval_terminal from PropSnd.NumeralRule.Interpretation in
open private vector_positive_fresh_terminal from PropSnd.NumeralRule.PositiveHistoryPositiveSuccessor in
theorem pa_d3WitnessTerminalTransfer : (𝗣𝗔 : ArithmeticTheory) ⊢ d3WitnessTerminalTransfer := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] d3WitnessTerminalTransfer
  simp [d3WitnessTerminalTransfer]
  intro i K p m n q hTerm hW hQ
  have eT : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,n,m,p,K,i] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 6),#3,#2] j)) = ![K,p,m] := by
    funext j; fin_cases j <;> rfl
  have eW : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,n,m,p,K,i] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 6),#5,#4,#2] j)) = ![n,i,K,m] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,n,m,p,K,i] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 6),#5,#4,#3] j)) = ![q,i,K,p] := by
    funext j; fin_cases j <;> rfl
  have eO : (fun j => FirstOrder.Semiterm.val (standardModel M) ![q,n,m,p,K,i] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 6),#0,#1] j)) = ![K,q,n] := by
    funext j; fin_cases j <;> rfl
  rw [eT] at hTerm
  rw [eW,d3WitnessGraph_read] at hW
  rw [eQ,d3AtSuccGraph_read] at hQ
  rw [eO,eval_terminal]
  change n = _ at hW
  change q = _ at hQ
  rw [hW,hQ]
  exact ⟨Internal.sent_atCode vectorNamedProvability (i+1) K p,
    positiveInstanceMatrix_wrapped (Internal.only_template vectorNamedProvability K i) m,
    vector_positive_fresh_terminal i K p m hTerm⟩

end
end PropSnd.NumeralRule.PositiveHistory
