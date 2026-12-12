import PropSnd.NumeralRule.NativeD1OpaqueBox

/-! D1 for fixed certified families. The hypothesis is arithmetic
provability at every input in every PA-model, not an algorithm for
selecting the corresponding unboxed derivations. We compile the
*boxed* certificates, using a single standard PA coefficient as in
the specialization for the opaque diagonal. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (Circuit seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold

open NamedEncode PropSnd.Arithmetic.Code PropSnd.Witness WitnessVectorBase

def IsTheoremFamily (w : Wire) : Prop :=
  ∀ {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (i K : M),
    Sent (w.value.eval ⟪i,K⟫) ∧
      (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (w.value.eval ⟪i,K⟫))

theorem family_zero (w : Wire) (h : IsTheoremFamily w) (i K J : V) :
    Semiformula.Evalbm V ![J,w.value.eval ⟪i,K⟫] (stage vectorNamedProvability 0) := by
  obtain ⟨hs,d,hd⟩ := h i K
  apply (eval_stage vectorNamedProvability 0 J _).mpr
  refine ⟨hs,?_⟩
  exact (vectorNamedProvability_exact ![J,w.value.eval ⟪i,K⟫]).mpr
    ⟨d,native_PA_proof_in_extension hd⟩

theorem pa_familyCoeff (w : Wire) (h : IsTheoremFamily w) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' NativeGroundBoxSeed.body w.relation := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff, NativeGroundBoxSeed.body,tripleSlots]
  intro J K i f hf
  have e : (fun q => FirstOrder.Semiterm.val (standardModel M) ![f,i,K,J] Empty.elim
      (![ #3,#0 ] q)) = ![J,f] := by
    funext q; fin_cases q <;> simp
  rw [normalFormula_eval,w.exactGraph] at hf
  rw [e,normalFormula_eval,hf]
  exact family_zero w h i K J

def familyZeroP (w : Wire) (h : IsTheoremFamily w) := Program.fst (boxedState w (pa_familyCoeff w h))
def familyZeroTarget (w : Wire) (h : IsTheoremFamily w) := Program.snd (boxedState w (pa_familyCoeff w h))

theorem familyZeroP_primrec (w : Wire) (h : IsTheoremFamily w) :
    Primrec (Native.run (familyZeroP w h)) := Native.run_primrec _

attribute [local irreducible] boxedState vectorNamedProvability encodeFormula
theorem familyZeroP_checked (w : Wire) (h : IsTheoremFamily w) (i K J : V) :
    let t := encodeFormula (Internal.atCode vectorNamedProvability 0 J (w.value.eval ⟪i,K⟫))
    Proof 0 ((familyZeroP w h).eval ⟪i,K,J⟫) t ∧ (familyZeroTarget w h).eval ⟪i,K,J⟫ = t := by
  have v := boxedState_checked w (pa_familyCoeff w h) i K J
  simpa only [familyZeroP,familyZeroTarget,Program.eval_fst,Program.eval_snd] using v

theorem paVerifiesFamilyZero (w : Wire) (h : IsTheoremFamily w) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs (familyZeroP w h) (familyZeroTarget w h) := by
  apply pa_outputs
  intro M _ _ x
  have e : x = ⟪π₁ x,π₁ (π₂ x),π₂ (π₂ x)⟫ := by simp
  have hh := familyZeroP_checked w h (π₁ x) (π₁ (π₂ x)) (π₂ (π₂ x))
  rw [e,hh.2]
  exact hh.1

end
end PropSnd.NumeralRule.NativeD1Wire
