import PropSnd.NumeralRule.NativeLiteralJointCoefficient
import PropSnd.NumeralRule.NativeFourBinderSpecialize

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeProofNumeralSpecialize NativeLiteralVectorImp PositiveHistory PropSnd.Definability
open NativeFixedNormalize (normalFormula normalFormula_eval)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

open private adj arr useMP from PropSnd.NumeralRule.NativeLiteralPairProof
open private useMP_checked useMP_next from PropSnd.NumeralRule.NativeLiteralAdjoinProof
open PropSnd.Arithmetic.Code (interp_conj)

private def jointCoeffSentence : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' jointCoefficient
private def proofNat : ℕ := ⌜paJointCoefficient.get⌝
private def formNat : ℕ := ⌜jointCoeffSentence⌝

private def jointSeed : Program :=
  let p := Program.fst .arg
  let q := Program.snd .arg
  .call (binderFold 4) (.pair (.pair (.constant proofNat) (.constant formNat))
    (arr [p,q,.arg,.conj p q]))

def jointLiteralStateP : Program :=
  useMP (useMP jointSeed (.call NativeLiteralPairProof.pairProof .arg))
    (.call NativeLiteralMulAddGraph.mulAddProof (.pair .arg (.pair (.constant 4) (.constant 2))))

attribute [local irreducible] jointCoefficient proofNat formNat binderFold

private theorem seed_cert (p q : V) :
    Proof 0 (π₁ (jointSeed.eval ⟪p,q⟫)) (π₂ (jointSeed.eval ⟪p,q⟫)) ∧
    π₂ (jointSeed.eval ⟪p,q⟫) = (NativeLiteralPairProof.targetF p q ➝
      NativeLiteralMulAddGraph.targetF ⟪p,q⟫ 4 2 ➝ jointLiteralTarget p q).val := by
  let B : F V 4 := ⌜jointCoefficient⌝
  let f : F V 0 := ∀' ∀' ∀' ∀' B
  have e₁ : (↑formNat : V) = (⌜jointCoeffSentence⌝ : V) :=
    by simpa only [formNat] using FirstOrder.Sentence.coe_quote_eq_quote (V:=V) jointCoeffSentence
  have e₂ : (↑formNat : V) = f.val := e₁.trans (by
    simp only [f,B,jointCoeffSentence,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all])
  have e₃ : (↑proofNat : V) = (⌜paJointCoefficient.get⌝ : V) :=
    by simpa only [proofNat] using coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) paJointCoefficient.get
  have hd : Proof 0 (↑proofNat : V) f.val := by
    rw [←e₂,e₁,e₃,proof_empty]
    exact proof_of_quote_proof (V:=V) (L:=ℒₒᵣ) paJointCoefficient.get
  have hp : Prefix 4 f.val := .succ (.succ (.succ (.succ (.zero B.isSemiformula.isUFormula))))
  have e : jointSeed.eval ⟪p,q⟫ = (binderFold 4).eval ⟪⟪(proofNat : V),f.val⟫,
      ?[p,q,⟪p,q⟫,Code.and p q]⟫ := by
    simp only [jointSeed,arr,List.foldr_cons,List.foldr_nil,adj,
      Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,
      Program.eval_zero,Program.eval_one,Program.eval_plus,Program.eval_constant,pi₁_pair,pi₂_pair,
      ←adjoin_def,interp_conj,e₂]
  rw [e]
  exact ⟨binderFold_checked (0:V) 4 _ _ _ hp hd,
    (binderFold_four_target (↑proofNat : V) p q ⟪p,q⟫ (Code.and p q) B).trans
      (congrArg (fun x : F V 0 => x.val) (jointCoeff_exact p q))⟩

attribute [local irreducible] jointSeed mpState NativeLiteralMulAddGraph.mulAddProof
  NativeLiteralPairProof.pairProof

theorem jointLiteralStateP_checked (p q : V) :
    Proof 0 (π₁ (jointLiteralStateP.eval ⟪p,q⟫)) (jointLiteralTarget p q).val ∧
      π₂ (jointLiteralStateP.eval ⟪p,q⟫) = (jointLiteralTarget p q).val := by
  have h := seed_cert p q
  simp only [jointLiteralStateP,useMP,Program.eval_call,Program.eval_pair,Program.eval_arg,
    Program.eval_constant,Nat.cast_ofNat]
  exact useMP_next (useMP_checked h.1 h.2 (NativeLiteralPairProof.pairProof_checked p q))
    (NativeLiteralMulAddGraph.mulAddProof_checked ⟪p,q⟫ (4:V) 2)

def jointLiteralProofP : Program := .fst jointLiteralStateP
def jointLiteralTargetP : Program := .snd jointLiteralStateP

theorem jointLiteralProofP_primrec : Primrec (Native.run jointLiteralProofP) := Native.run_primrec _

def verifyJointGraph : Sentence ℒₒᵣ :=
  “∀ p q, ∃ x d f, !pairDef x p q ∧ !jointLiteralProofP.graph d x ∧
     !jointLiteralTargetP.graph f x ∧ !PA.proof.sigma d f”

theorem paVerifiesJointGraph : (𝗣𝗔 : ArithmeticTheory) ⊢ verifyJointGraph := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verifyJointGraph,models_iff,(Program.impl _).spec.iff]
  intro p q
  change PA.Proof (jointLiteralProofP.eval ⟪p,q⟫) (jointLiteralTargetP.eval ⟪p,q⟫)
  rw [jointLiteralProofP,jointLiteralTargetP,Program.eval_fst,Program.eval_snd,
    (jointLiteralStateP_checked p q).2]
  exact (proof_empty _ _).mp (jointLiteralStateP_checked p q).1

end
end PropSnd.NumeralRule.NativeJointTerminal

