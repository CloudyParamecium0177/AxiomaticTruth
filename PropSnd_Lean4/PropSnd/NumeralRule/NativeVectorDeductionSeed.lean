import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeFixedFormulaQuote
import PropSnd.NumeralRule.WitnessVectorDeduction
import PropSnd.NumeralRule.NativeProofNumeralSpecialize
import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Coding
/-! Fixed standard native PA proof quotation for the literal rank-zero
guarded deduction sentence. This is the initial state, not the internal
rank-successor proof-producing recurrence. -/
namespace PropSnd.NumeralRule.NativeVectorDeductionSeed
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code NamedEncode NativeFixedNormalize WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

private def iGraph : Semisentence ℒₒᵣ 3 :=
  binaryApp (Program.imp (.fst .arg) (.snd .arg))

def N0 : Semisentence ℒₒᵣ 2 := normalFormula (stage vectorNamedProvability 0)

/-- Parameters carry the actual append and implication codes, before
any proof-generating specialization under closed graph computations. -/
def dedSeed : Sentence ℒₒᵣ :=
  “∀ K v w J z, !(normalFormula sentenceDef) v → !(normalFormula sentenceDef) w →
    !(normalFormula concatDef.val) J K v → !(normalFormula iGraph) z v w →
    (!N0 J w ↔ !N0 K z)”

private theorem eval_N0 {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (k w : V) :
    Semiformula.Evalbm V ![k,w] N0 ↔ Code.Sent w ∧ VBase k w :=
  (normalFormula_eval _ _).trans (eval_stage _ _ _ _)

set_option maxHeartbeats 700000 in
theorem pa_dedSeed : (𝗣𝗔 : ArithmeticTheory) ⊢ dedSeed := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [dedSeed,models_iff,normalFormula_eval,iGraph]
  intro K v w J z hv hw hJ hZ
  have lhs : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,J,w,v,K] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 5), #2] i)) = ![J,w] := by
    funext i
    fin_cases i <;> rfl
  have rhs : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,J,w,v,K] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5), #0] i)) = ![K,z] := by
    funext i
    fin_cases i <;> rfl
  rw [lhs,rhs,eval_N0,eval_N0]
  subst J z
  exact ⟨fun h => ⟨sentImp _ _ hv hw,(vector_base_deduction hv).mp h.2⟩,
    fun h => ⟨hw,(vector_base_deduction hv).mpr h.2⟩⟩

def dedSeedNat : ℕ := ⌜pa_dedSeed.get⌝

theorem dedSeedNat_ok {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :
    (𝗣𝗔 : ArithmeticTheory).Proof (dedSeedNat : V) (⌜dedSeed⌝ : V) := by
  change (𝗣𝗔 : ArithmeticTheory).Proof (↑(⌜pa_dedSeed.get⌝ : ℕ) : V) (⌜dedSeed⌝ : V)
  rw [coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) pa_dedSeed.get


section ClosedInstances
open NativeProofNumeralSpecialize NativeOpen PropSnd.Definability
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def seedMatrix : Semisentence ℒₒᵣ 5 :=
  “z J w v K. !(normalFormula sentenceDef) v → !(normalFormula sentenceDef) w →
    !(normalFormula concatDef.val) J K v → !(normalFormula iGraph) z v w →
    (!N0 J w ↔ !N0 K z)”

private theorem seedShape : dedSeed = ∀' ∀' ∀' ∀' ∀' seedMatrix := rfl

def seedFormulaNat : Nat := ⌜dedSeed⌝

private theorem seedFormulaCodeExact : (seedFormulaNat:V) = ⌜dedSeed⌝ :=
  FirstOrder.Sentence.coe_quote_eq_quote _

private theorem embAll {n : Nat} (p : Semisentence ℒₒᵣ (n+1)) :
    (Rewriting.emb (∀' p) : SyntacticSemiformula ℒₒᵣ n) =
      ∀' (Rewriting.emb p : SyntacticSemiformula ℒₒᵣ (n+1)) := by
  change (∀' FirstOrder.Semiformula.rewAux (Rew.emb (L:=ℒₒᵣ) (n:=n)).q p) = _
  rw [Rew.q_emb]
  rfl

private theorem fivePrefix (F : Semisentence ℒₒᵣ 5) :
    Prefix 5 (⌜∀' ∀' ∀' ∀' ∀' F⌝ : V) := by
  simp only [FirstOrder.Sentence.quote_def,embAll,FirstOrder.Semiformula.quote_all]
  exact .succ (.succ (.succ (.succ (.succ
    (.zero (⌜F⌝ : Bootstrapping.Semiformula V ℒₒᵣ 5).isSemiformula.isUFormula)))))

private theorem seedPrefix : Prefix 5 (seedFormulaNat:V) := by
  rw [seedFormulaCodeExact,seedShape]
  exact fivePrefix seedMatrix

private def addEntry (h t : Program) : Program := .plus (.pair h t) .one

private def inputArgs : Program :=
  let k := Program.fst .arg
  let v := Program.fst (.snd .arg)
  let w := Program.snd (.snd .arg)
  addEntry k (addEntry v (addEntry w
    (addEntry (.snoc k v) (addEntry (Program.imp v w) .zero))))

@[simp] theorem inputArgs_exact (k v w : V) :
    inputArgs.eval ⟪k,v,w⟫ = ?[k,v,w,concat k v,Code.imp v w] := by
  simp [inputArgs,addEntry,adjoin_def]

/-- PR proof/target pair of the guarded closed instance at literal
`K,v,w,K++v,v→w`; no proof of the four guards is assumed or
computed by this program. -/
def guardedInstance : Program :=
  .call (binderFold 5) (.pair (.pair (.constant dedSeedNat) (.constant seedFormulaNat)) inputArgs)

theorem guardedInstance_primrec : Primrec (Native.run guardedInstance) :=
  Native.run_primrec _

theorem guardedInstance_checked (k v w : V) :
    let q := guardedInstance.eval ⟪k,v,w⟫
    (𝗣𝗔 : ArithmeticTheory).Proof (π₁ q) (π₂ q) := by
  have hp : FinitePAProof.Proof 0 (dedSeedNat:V) (seedFormulaNat:V) := by
    rw [seedFormulaCodeExact,FinitePAProof.proof_empty]
    exact dedSeedNat_ok
  have h := binderFold_checked (0:V) 5 _ _ (inputArgs.eval ⟪k,v,w⟫) seedPrefix hp
  rw [FinitePAProof.proof_empty] at h
  simpa [guardedInstance] using h


def guardedProofP : Program := .fst (.call guardedInstance .arg)
def guardedTargetP : Program := .snd (.call guardedInstance .arg)

def guardedVerification : Sentence ℒₒᵣ :=
  “∀ a, ∃ d f, !guardedProofP.graph d a ∧ !guardedTargetP.graph f a ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

theorem paVerifiesGuarded : (𝗣𝗔 : ArithmeticTheory) ⊢ guardedVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have he (a : M) : (𝗣𝗔 : ArithmeticTheory).Proof (guardedProofP.eval a) (guardedTargetP.eval a) := by
    have ha : ⟪π₁ a,π₁ (π₂ a),π₂ (π₂ a)⟫ = a := by simp
    simpa only [ha,guardedProofP,guardedTargetP, Program.eval_fst,Program.eval_snd,
      Program.eval_call,Program.eval_arg] using
      (guardedInstance_checked (π₁ a) (π₁ (π₂ a)) (π₂ (π₂ a)))
  simpa [guardedVerification,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using he

#print axioms paVerifiesGuarded

#print axioms guardedInstance_primrec
#print axioms guardedInstance_checked
end ClosedInstances

#print axioms pa_dedSeed
#print axioms dedSeedNat_ok
end
end PropSnd.NumeralRule.NativeVectorDeductionSeed
