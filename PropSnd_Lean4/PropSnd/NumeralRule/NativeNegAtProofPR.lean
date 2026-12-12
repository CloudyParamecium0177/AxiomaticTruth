import PropSnd.NumeralRule.NativePackedWirePR

/-! Native closed PA proof codes for arbitrary stage arguments. The first
target is the literal negated stage graph used by STEP. The second is the
existing normalized D3 evaluation graph, now with unrestricted w. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open PropSnd.Witness WitnessVectorBase PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

def plainAtWire := projW (stageWire vectorNamedProvability) true
def negAtWire := negW (projW (stageWire vectorNamedProvability) true)

attribute [local irreducible] vectorNamedProvability stageWire projW negW d3AtGraph

theorem plainAtWire_exact (i K w : V) :
    plainAtWire.value.eval ⟪i,K,w⟫ = Internal.atCode vectorNamedProvability i K w := by
  simp only [plainAtWire,projW_exact,stageWire_exact,if_true,pi₂_pair]

theorem negAtWire_exact (i K w : V) :
    negAtWire.value.eval ⟪i,K,w⟫ = Code.neg (Internal.atCode vectorNamedProvability i K w) := by
  rw [negAtWire,negW_exact]
  exact congrArg Code.neg (plainAtWire_exact i K w)

attribute [local irreducible] negAtWire plainAtWire

def negAtGraph : Semisentence ℒₒᵣ 4 :=
  “z i K w. ∃ s, !NativeLiteralPairProof.graph s K w ∧ !negAtWire.relation z i s”

open private graph_eval from PropSnd.NumeralRule.NativeLiteralPairProof in
theorem negAtGraph_read (v : Fin 4 → V) :
    Semiformula.Evalbm V v negAtGraph ↔
      v 0 = Code.neg (Internal.atCode vectorNamedProvability (v 1) (v 2) (v 3)) := by
  simp [negAtGraph,tripleSlots,graph_eval,negAtWire.exactGraph,negAtWire_exact]

theorem negAtTransport : PackedTransport negAtWire negAtGraph := by
  intro M _ _ i K w
  exact (negAtGraph_read _).mpr (negAtWire_exact i K w)

def negAtProofP : Program := .fst (packedState negAtWire negAtGraph negAtTransport)
def negAtTargetP : Program := .snd (packedState negAtWire negAtGraph negAtTransport)

theorem negAtProofP_primrec : Primrec (Native.run negAtProofP) := Native.run_primrec _

attribute [local irreducible] negAtGraph packedState

theorem negAtProofP_checked (i K w : V) :
    Proof 0 (negAtProofP.eval ⟪i,K,w⟫) ((⌜negAtGraph⌝ : F V 4).subst
      ![SNum (Code.neg (Internal.atCode vectorNamedProvability i K w)),SNum i,SNum K,SNum w]).val := by
  have h := (packedState_checked negAtWire negAtGraph negAtTransport i K w).1
  rw [negAtWire_exact] at h
  rw [negAtProofP,Program.eval_fst]
  exact h

theorem negAtTargetP_exact (i K w : V) :
    negAtTargetP.eval ⟪i,K,w⟫ = ((⌜negAtGraph⌝ : F V 4).subst
      ![SNum (Code.neg (Internal.atCode vectorNamedProvability i K w)),SNum i,SNum K,SNum w]).val := by
  have h := (packedState_checked negAtWire negAtGraph negAtTransport i K w).2
  rw [negAtWire_exact] at h
  rw [negAtTargetP,Program.eval_snd]
  exact h

theorem paVerifiesNegAt : (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs negAtProofP negAtTargetP :=
  paVerifiesPacked negAtWire negAtGraph negAtTransport

theorem plainAtTransport : PackedTransport plainAtWire (normalFormula d3AtGraph) := by
  intro M _ _ i K w
  rw [normalFormula_eval,d3AtGraph_read]
  exact plainAtWire_exact i K w

def plainAtProofP : Program := .fst (packedState plainAtWire (normalFormula d3AtGraph) plainAtTransport)
def plainAtTargetP : Program := .snd (packedState plainAtWire (normalFormula d3AtGraph) plainAtTransport)

theorem plainAtProofP_primrec : Primrec (Native.run plainAtProofP) := Native.run_primrec _

theorem plainAtProofP_checked (i K w : V) :
    Proof 0 (plainAtProofP.eval ⟪i,K,w⟫)
      (at4 (Internal.atCode vectorNamedProvability i K w) i K w).val := by
  have h := (packedState_checked plainAtWire (normalFormula d3AtGraph) plainAtTransport i K w).1
  rw [plainAtWire_exact] at h
  rw [plainAtProofP,Program.eval_fst]
  exact h

theorem plainAtTargetP_exact (i K w : V) :
    plainAtTargetP.eval ⟪i,K,w⟫ = (at4 (Internal.atCode vectorNamedProvability i K w) i K w).val := by
  have h := (packedState_checked plainAtWire (normalFormula d3AtGraph) plainAtTransport i K w).2
  rw [plainAtWire_exact] at h
  rw [plainAtTargetP,Program.eval_snd]
  exact h

theorem paVerifiesPlainAt : (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs plainAtProofP plainAtTargetP :=
  paVerifiesPacked plainAtWire (normalFormula d3AtGraph) plainAtTransport

end
end PropSnd.NumeralRule.NativeD1Wire
