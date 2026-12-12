import PropSnd.Reflection.NamedNativeTruthFull
import PropSnd.NumeralRule.FinitePAClosedReflection
import PropSnd.NumeralRule.NamedPremiseEncode
import PropSnd.NumeralRule.FoundationFreeNamesExact

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Arithmetic.Object PropSnd.Witness
open PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.NumeralRule.NamedEncode
open PropSnd.NumeralRule.FoundationFreeNames
open PropSnd.NumeralRule.FinitePAProof
open PropSnd.Reflection.OldKernel
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem encode_closedFormula {p : V} (hp : Code.Sent p) :
    ClosedFormula (encodeFormula p) :=
  (closedFormula_iff_shift).mpr ⟨(encode_signed p).1,encodeFormula_closed_shift hp⟩

/-- At a closed old input, the actual kernel closes an already closed
decoded formula, so the closure pass changes no part of its code. This
holds for every internal assignment, including zero, and is literal. -/
theorem named_kernelClose_exact {p : V} (hp : Sent p) (e : V) :
    kernelCloseInstance (encodeFormula p) e = foundationEnvFormula 0 (encodeFormula p) := by
  let q := foundationEnvFormula 0 (encodeFormula p)
  have hs : Sent q := named_native_roundtrip_sent hp
  have hlen : len (fvl q) = 0 := by
    by_contra hn
    have hfree := fvl_free (f := q) (i := 0) (lt_of_le_of_ne (zero_le _) (Ne.symm hn))
    exact ((freeIn_iff_zero _ _).mp hfree) (hs _ 0)
  change close q (PropSnd.Witness.restr (foundationOddEnv e) (fvl q)) = q
  simp [close,PropSnd.Hilbert.Simul.simul,hlen]

noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

/-- Finite-list PA reflection for the original named predicate, using the
actual finite list and the actual translated proof checker. No
regularity assumption on the original predicate is required. -/
theorem named_finite_PA_reflection {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    {K w : V} (hK : ∀ i < lh K, Sent (znth K i) ∧ T (znth K i))
    (hw : Sent w)
    (hp : Semiformula.Evalbm V ![K,w] namedProvability) : T w := by
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have hθ : (expanded T).toStruc ⊧ inductionSentenceRaw thetaB :=
    ct.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)
  have ind := thetaInduction_of_modelsRaw hθ
  have hP : Provable (encodePremises K) (encodeFormula w) :=
    (namedProvability_exact (![K,w] : Fin 2 → V)).mp hp
  have hS : ClosedAxiomList (encodePremises K) := by
    refine ⟨(encodePremises_exact K).1,?_⟩
    intro i hi
    rw [(encodePremises_exact K).2.1] at hi
    rw [(encodePremises_exact K).2.2 i hi]
    exact encode_closedFormula (hK i hi).1
  have hExtra : ∀ a, Listed (encodePremises K) a → T (kernelCloseInstance a 0) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := (listed_encodePremises K a).mp ha
    rw [named_kernelClose_exact (hK i hi).1]
    exact (named_native_roundtrip_truth cl ind (hK i hi).1).mpr (hK i hi).2
  have H := finite_PA_closed_reflection ct hS hExtra hP
  rw [named_kernelClose_exact hw] at H
  exact (named_native_roundtrip_truth cl ind hw).mp H

end
end PropSnd.Reflection
