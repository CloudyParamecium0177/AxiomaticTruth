import PropSnd.NumeralRule.NamedFormulaProgram
import Foundation.FirstOrder.Bootstrapping.DerivabilityCondition.D3

namespace PropSnd.NumeralRule.NativeCheckedRejection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local infix:40 " ⤔ " => Bootstrapping.Semiformula.subst
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Negative test with the ordinary native terminal checker, in fixed Σ₁
form, using the Π₁ presentation of deterministic derivation membership. -/
def rejectProof : 𝚺₁.Semisentence 3 := .mkSigma
  “d K w. ∃ j k q s, !lhDef j K ∧ !premisePrefixGraph k K j ∧
    !encodeFormulaGraph q w ∧ !insertDef s q 0 ∧
    (¬!fstIdxDef s d ∨ ¬!(FinitePAProof.blueprint.fixpointDefΔ₁.pi) d k)”

private theorem checkerPi (v : Fin 2 → V) :
    Semiformula.Evalbm V v FinitePAProof.blueprint.fixpointDefΔ₁.pi.val ↔
      FinitePAProof.Derivation (v 1) (v 0) := by
  letI := (FinitePAProof.construction (V:=V)).fixpoint_definedΔ₁
  have h := HierarchySymbol.Defined.iff_delta_pi (v:=v) (φ:=FinitePAProof.blueprint.fixpointDefΔ₁)
  have e : (fun i : Fin 1 => v i.succ) = ![v 1] := by
    funext i; match i with | ⟨0,_⟩ => rfl
  rw [e] at h
  exact h

theorem rejectProof_exact (v : Fin 3 → V) :
    Semiformula.Evalbm V v rejectProof.val ↔
      ¬ FinitePAProof.Proof (encodePremises (v 1)) (v 0) (encodeFormula (v 2)) := by
  simp [rejectProof,premisePrefix_defined.iff,encodeFormula_defined.iff,checkerPi,
    encodePremises,FinitePAProof.Proof,singleton_eq_insert,emptyset_def]
  tauto

theorem rejectAll_named_not (K w : V) :
    (∀ d, Semiformula.Evalbm V ![d,K,w] rejectProof.val) ↔
      ¬ Semiformula.Evalbm V ![K,w] namedProvability := by
  simp [rejectProof_exact,namedProvability_exact,FinitePAProof.Provable]

/-- Fixed-formula completeness only: despite arbitrary internal inputs,
the metalevel template has fixed standard syntactic complexity. This
does not assert literal equality with the old named numeral quotation. -/
theorem native_rejection_instance (v : Fin 3 → V)
    (h : ¬ FinitePAProof.Proof (encodePremises (v 1)) (v 0) (encodeFormula (v 2))) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (toNumVec v ⤔ ⌜rejectProof.val⌝) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  have hs : Hierarchy 𝚺 1 rejectProof.val := by cases rejectProof with | mkSigma _ h => exact h
  exact bold_sigma_one_complete (𝗣𝗔 : ArithmeticTheory) hs ((rejectProof_exact v).mpr h)

end
end PropSnd.NumeralRule.NativeCheckedRejection
