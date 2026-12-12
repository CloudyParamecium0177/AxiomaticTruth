import PropSnd.NumeralRule.PositiveHistoryPositiveGroundArithmetic
import PropSnd.NumeralRule.WitnessVectorJointLogic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def vectorImpGraph : Semisentence ℒₒᵣ 3 := binaryApp (Program.imp (.fst .arg) (.snd .arg))

theorem vectorImpGraph_read (v : Fin 3 → V) :
    Semiformula.Evalbm V v vectorImpGraph ↔ v 0 = Code.imp (v 1) (v 2) := by
  simp [vectorImpGraph,Program.imp]
  rfl

def terminalPostcompose : Sentence ℒₒᵣ :=
  “∀ K p q m a, !vectorImpGraph a p q → !sentenceDef q →
    !vectorNamedProvability K a → !(Internal.terminal vectorNamedProvability) K p m →
    !(Internal.terminal vectorNamedProvability) K q m”

open private eval_terminal from PropSnd.NumeralRule.Interpretation in
theorem pa_terminalPostcompose : (𝗣𝗔 : ArithmeticTheory) ⊢ terminalPostcompose := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] terminalPostcompose
  simp [terminalPostcompose]
  intro K p q m a hG hq ha hp
  have eG : (fun j => FirstOrder.Semiterm.val (standardModel M) ![a,m,q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 5),#3,#2] j)) = ![a,p,q] := by
    funext j; fin_cases j <;> rfl
  have eA : (fun j => FirstOrder.Semiterm.val (standardModel M) ![a,m,q,p,K] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#0] j)) = ![K,a] := by
    funext j; fin_cases j <;> rfl
  have eP : (fun j => FirstOrder.Semiterm.val (standardModel M) ![a,m,q,p,K] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#3,#1] j)) = ![K,p,m] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![a,m,q,p,K] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#2,#1] j)) = ![K,q,m] := by
    funext j; fin_cases j <;> rfl
  rw [eG,vectorImpGraph_read] at hG
  rw [eA] at ha
  rw [eP,eval_terminal] at hp
  rw [eQ,eval_terminal]
  rcases hp with ⟨_,hm,ht⟩
  have hA : VBase K (Code.imp p q) := hG ▸ ha
  exact ⟨hq,hm,vector_base_postcompose hm ht hA⟩

end
end PropSnd.NumeralRule.PositiveHistory
