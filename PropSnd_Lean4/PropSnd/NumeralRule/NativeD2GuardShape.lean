import PropSnd.NumeralRule.NativeD2Seed
import PropSnd.NumeralRule.NativeD2Zero
import PropSnd.NumeralRule.PositiveHistoryD2FromAnd
import PropSnd.NumeralRule.NativeLiteralJointGraphPR

namespace PropSnd.NumeralRule.NativeD2Literal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NativeDeductive (Form F Valid Plan seqP seq stack discharge discharge_ok seqP_ok)
open NamedEncode WitnessVectorBase
open NativeProofNumeralSpecialize (SNum)

open PositiveHistory NativeJointTerminal NativeFreshArithmetic
open NativeFixedNormalize (normalFormula normalFormula_eval)
open NativeDeductive (SG IG)
open private subst_closed_slots from PropSnd.NumeralRule.NativeReplaceCell

abbrev AG := normalFormula vectorAndGraph

private theorem imp_read (v : Fin 3 → V) :
    Semiformula.Evalbm V v IG ↔ v 0 = Code.imp (v 1) (v 2) :=
  (normalFormula_eval _ _).trans (vectorImpGraph_read _)

private theorem and_read (v : Fin 3 → V) :
    Semiformula.Evalbm V v AG ↔ v 0 = Code.and (v 1) (v 2) :=
  (normalFormula_eval _ _).trans (vectorAndGraph_read _)

private theorem sent_read (v : Fin 1 → V) :
    Semiformula.Evalbm V v SG ↔ Code.Sent (v 0) := by
  rw [normalFormula_eval]; simp

private theorem vec_read (v : Fin 2 → V) :
    Semiformula.Evalbm V v VG ↔ VBase (v 0) (v 1) := by
  have e : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  exact (normalFormula_eval _ _).trans
    (congrArg (fun a => Semiformula.Evalbm V a vectorNamedProvability) e).to_iff

/-- Arithmetic certificate, independent of the rank. In particular, the
last ordinary theorem is checked inside VBase for *the same* K. -/
def guardBody : Semisentence ℒₒᵣ 6 :=
  “c A t q p K. !SG p → !SG q → !IG t p q → !AG A p t → !IG c A q →
    (!IG c A q ∧ !SG q ∧ !VG K c)”

theorem guardValid : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' ∀' guardBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' ∀' ∀' guardBody)
  simp only [guardBody,Semiformula.eval_all,LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_and,LogicalConnective.Prop.and_eq]
  intro K p q t A c hp hq ht hA hc
  simp [imp_read,and_read,sent_read,vec_read] at hp hq ht hA hc ⊢
  subst t A c
  exact ⟨rfl,hq,vectorD2Ordinary K p q hp hq⟩

def joint (p q : V) := Code.and p (Code.imp p q)

def guardF (K p q : V) : Form V :=
  G K (SNum (joint p q)) (SNum q) (SNum (Code.imp (joint p q) q))

def guardCut (K p q : V) : Form V :=
  NativeSentenceProofFold.sentF p ➝ NativeSentenceProofFold.sentF q ➝
    NativeLiteralVectorImp.targetF p q ➝ jointLiteralTarget p (Code.imp p q) ➝
    NativeLiteralVectorImp.targetF (joint p q) q ➝ guardF K p q

theorem guardShape (K p q : V) :
    (⌜guardBody⌝ : F V 6).subst ![SNum (Code.imp (joint p q) q),SNum (joint p q),
      SNum (Code.imp p q),SNum q,SNum p,SNum K] = guardCut K p q := by
  let t := Code.imp p q
  let A := joint p q
  let c := Code.imp A q
  let ts : Bootstrapping.SemitermVec V ℒₒᵣ 6 0 := ![SNum c,SNum A,SNum t,SNum q,SNum p,SNum K]
  have hp := subst_closed_slots SG (![(#4 : ClosedSemiterm ℒₒᵣ 6)]) ts
    ![SNum p] (by intro i; fin_cases i; simp [ts])
  have hq := subst_closed_slots SG (![(#3 : ClosedSemiterm ℒₒᵣ 6)]) ts
    ![SNum q] (by intro i; fin_cases i; simp [ts])
  have ht := subst_closed_slots IG (![(#2 : ClosedSemiterm ℒₒᵣ 6),#4,#3]) ts
    ![SNum t,SNum p,SNum q] (by intro i; fin_cases i <;> simp [ts])
  have hA := subst_closed_slots AG (![(#1 : ClosedSemiterm ℒₒᵣ 6),#4,#2]) ts
    ![SNum A,SNum p,SNum t] (by intro i; fin_cases i <;> simp [ts])
  have hc := subst_closed_slots IG (![(#0 : ClosedSemiterm ℒₒᵣ 6),#1,#3]) ts
    ![SNum c,SNum A,SNum q] (by intro i; fin_cases i <;> simp [ts])
  have hv := subst_closed_slots VG (![(#5 : ClosedSemiterm ℒₒᵣ 6),#0]) ts
    ![SNum K,SNum c] (by intro i; fin_cases i <;> simp [ts])
  change (⌜guardBody⌝ : F V 6).subst ts = _
  simp only [guardBody,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.and,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_and,hp,hq,ht,hA,hc,hv]
  rfl

end
end PropSnd.NumeralRule.NativeD2Literal

