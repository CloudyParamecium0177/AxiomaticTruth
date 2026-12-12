import PropSnd.NumeralRule.NativeLiteralMulAddGraph
import PropSnd.NumeralRule.NativeLiteralPairProof
import PropSnd.NumeralRule.PositiveHistoryTerminalArithmetic

namespace PropSnd.NumeralRule.NativeLiteralVectorImp
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize NativeProofNumeralSpecialize FinitePAProof
open PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

private abbrev Tag := NativeLiteralMulAddGraph.graph
private abbrev Pair := NativeLiteralPairProof.graph
private abbrev IGraph := normalFormula vectorImpGraph

def tagNumeral {n : Nat} : Nat → ClosedSemiterm ℒₒᵣ n
  | 0 => ‘0’
  | k+1 => ‘!!(tagNumeral k) + 1’

def vectorImpCoefficient : Semisentence ℒₒᵣ 6 :=
  “z e d c q p.
    !Tag c q !!(tagNumeral 4) !!(tagNumeral 1) →
    !Pair d p c →
    !Tag e d !!(tagNumeral 4) !!(tagNumeral 2) →
    !Tag z e !!(tagNumeral 4) !!(tagNumeral 1) →
    !IGraph z p q”

private theorem lit_eval {n : Nat} (v : Fin n → V) (k : Nat) :
    FirstOrder.Semiterm.val (standardModel V) v Empty.elim (tagNumeral k) = ↑k := by
  induction k <;> simp [tagNumeral, *]
  
open private graph_eval from PropSnd.NumeralRule.NativeLiteralPairProof in
theorem paVectorImpCoefficient : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' ∀' vectorImpCoefficient := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' ∀' ∀' vectorImpCoefficient)
  simp [vectorImpCoefficient,normalFormula_eval]
  intro p q c d e z hc hd he hz
  let v : Fin 6 → M := ![z,e,d,c,q,p]
  have h₁ : (fun j => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 6),#4,tagNumeral 4,tagNumeral 1] j)) = ![c,q,(4:M),1] := by
    funext j; fin_cases j <;> simp [v,lit_eval]
  have h₂ : (fun j => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 6),#5,#3] j)) = ![d,p,c] := by
    funext j; fin_cases j <;> rfl
  have h₃ : (fun j => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 6),#2,tagNumeral 4,tagNumeral 2] j)) = ![e,d,(4:M),2] := by
    funext j; fin_cases j <;> simp [v,lit_eval]
  have h₄ : (fun j => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 6),#1,tagNumeral 4,tagNumeral 1] j)) = ![z,e,(4:M),1] := by
    funext j; fin_cases j <;> simp [v,lit_eval]
  have h₅ : (fun j => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 6),#5,#4] j)) = ![z,p,q] := by
    funext j; fin_cases j <;> rfl
  rw [h₁,NativeLiteralMulAddGraph.graph_read] at hc
  rw [h₂,graph_eval] at hd
  rw [h₃,NativeLiteralMulAddGraph.graph_read] at he
  rw [h₄,NativeLiteralMulAddGraph.graph_read] at hz
  rw [h₅,vectorImpGraph_read]
  change c = q*4+1 at hc
  change d = ⟪p,c⟫ at hd
  change e = d*4+2 at he
  change z = e*4+1 at hz
  change z = Code.imp p q
  rw [hz,he,hd,hc]
  rfl

def vectorImpCoefficientSentence : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' ∀' ∀' vectorImpCoefficient

def vectorImpCoeffProofNat : Nat := ⌜paVectorImpCoefficient.get⌝

def vectorImpCoeffFormulaNat : Nat := ⌜vectorImpCoefficientSentence⌝

theorem vectorImpCoeffNative :
    FinitePAProof.Proof 0 (vectorImpCoeffProofNat : V) (vectorImpCoeffFormulaNat : V) := by
  let f := vectorImpCoefficientSentence
  have hd : (vectorImpCoeffProofNat : V) = (⌜paVectorImpCoefficient.get⌝ : V) :=
    coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) paVectorImpCoefficient.get
  have hf : (vectorImpCoeffFormulaNat : V) = (⌜f⌝ : V) :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) f
  rw [FinitePAProof.proof_empty,hd,hf]
  exact proof_of_quote_proof (V:=V) (L:=ℒₒᵣ) paVectorImpCoefficient.get

end
end PropSnd.NumeralRule.NativeLiteralVectorImp
