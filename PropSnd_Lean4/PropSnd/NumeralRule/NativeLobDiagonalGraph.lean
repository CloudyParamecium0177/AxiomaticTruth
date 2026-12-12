import PropSnd.NumeralRule.NativeLobDiagonalSyntax
import PropSnd.NumeralRule.NativeInRangeCertificate

namespace PropSnd.NumeralRule.NativeLobDiagonalGraph
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode NativeFixedNormalize
open NativeLobDiagonalSyntax
open scoped LO.FirstOrder.Arithmetic

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

private theorem diagGuard_hierarchy : Hierarchy 𝚺 1 diagGuard := by
  unfold diagGuard
  cases diagGuardSigma with | mkSigma _ hp => exact hp

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private trueSigmaPair from PropSnd.NumeralRule.NativeInRangeCertificate in
theorem diagGuard_native (p d : V) (h : d = replace 2 (num p) p) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (qf 3 ![num d,num p] diagGuard)) := by
  apply trueSigmaPair diagGuard_hierarchy
  exact (diagGuard_exact ![d,p]).mpr h

/-- Proof of functionality for the exact normalized fixed graph. This
is a standard PA derivation, whose proof can be specialized at arbitrary
internal numerals, not a truth-evaluation principle for the stage. -/
theorem diagGuard_normalized_functional : (𝗣𝗔 : ArithmeticTheory) ⊢
    “∀ d p, !(normalFormula diagGuard) d p → ∀ y, !(normalFormula diagGuard) y p ↔ d = y” := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,normalFormula_eval,diagGuard_exact]
  intro d p h y
  rw [h]
  exact eq_comm


end PropSnd.NumeralRule.NativeLobDiagonalGraph
