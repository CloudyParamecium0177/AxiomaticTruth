import PropSnd.NumeralRule.NativeExpandedCoding
import PropSnd.NumeralRule.PositiveHistoryObject
import Foundation.FirstOrder.Bootstrapping.DerivabilityCondition.D1

/-! A Δ₁ presentation of the original source theory via its already
proved equivalence with typed compositional truth and propositional
soundness. The extra REG sentence is retained on both sides. -/
namespace PropSnd.NumeralRule.NativeExpanded
open LO LO.Entailment LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
attribute [local instance] languageCode languageDef languageFinite PAInductionRecognizer.paDeltaOne

/-- A PA recognizer on arithmetic codes need not reject malformed codes.
The guard makes the use of its membership theorem legitimate. -/
def arithGuard : 𝚫₁.Semisentence 1 := .mkDelta
  (.mkSigma “p. !(isSemiformula ℒₒᵣ).sigma 0 p”)
  (.mkPi “p. !(isSemiformula ℒₒᵣ).pi 0 p”)

theorem arithGuard_defined {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗜𝚺₁] :
    𝚫₁-Predicate[V] (IsFormula ℒₒᵣ) via arithGuard := .mk
  ⟨fun v => by simp [arithGuard,HierarchySymbol.Semiformula.val_sigma],
   fun v => by simp [arithGuard,HierarchySymbol.Semiformula.val_sigma,IsFormula]⟩

theorem lifted_axioms_iff (φ : SyntacticFormula L) :
    (IsFormula ℒₒᵣ (⌜φ⌝ : ℕ) ∧ (⌜φ⌝ : ℕ) ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class) ↔
      ∃ τ ∈ (𝗣𝗔 : ArithmeticTheory).lMap incl, φ = τ := by
  constructor
  · rintro ⟨hg,ha⟩
    obtain ⟨γ,hγ⟩ := IsSemiformula.sound hg
    rw [←hγ,Δ₁Class.mem_iff_s] at ha
    obtain ⟨σ,hσ,rfl⟩ := ha
    refine ⟨lift σ,⟨σ,hσ,rfl⟩,?_⟩
    apply (FirstOrder.Semiformula.quote_inj_iff (V:=ℕ) (L:=L)).mp
    exact hγ.symm.trans (quote_lift σ).symm
  · rintro ⟨_,⟨σ,hσ,rfl⟩,rfl⟩
    change IsFormula ℒₒᵣ (⌜lift σ⌝ : ℕ) ∧ (⌜lift σ⌝ : ℕ) ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class
    rw [quote_lift]
    exact ⟨Sentence.quote_isSemiformula₀ σ,Δ₁Class.mem_iff.mpr hσ⟩

def liftedPADelta : ((𝗣𝗔 : ArithmeticTheory).lMap incl).Δ₁ where
  ch := arithGuard ⋏ (𝗣𝗔 : ArithmeticTheory).Δ₁ch
  mem_iff φ := by
    rw [HierarchySymbol.Semiformula.val_and,LogicalConnective.HomClass.map_and]
    change (ℕ ⊧/![⌜φ⌝] arithGuard.val ∧ (⌜φ⌝ : ℕ) ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class) ↔ _
    exact (and_congr ((arithGuard_defined (V:=ℕ)).df ![⌜φ⌝]) Iff.rfl).trans (lifted_axioms_iff φ)
  isDelta1 := HierarchySymbol.Semiformula.ProvablyProperOn.ofProperOn.{0} _ fun V _ _ =>
    HierarchySymbol.Semiformula.ProperOn.and (arithGuard_defined (V:=V)).proper (by simp)

def base : Theory L := CTSnd + {regSentence}

def baseDelta : base.Δ₁ :=
  (((((Theory.Δ₁.ofFinite _ Theory.EqAxiom.finite).add liftedPADelta).add
    (Theory.Δ₁.singleton clauseSentence)).add (Theory.Δ₁.singleton typing)).add
      (Theory.Δ₁.singleton sndH)).add (Theory.Δ₁.singleton regSentence)

theorem base_models_standard : (expanded Standard.StdT).toStruc ⊧* base := by
  constructor
  intro σ h
  rcases h with h | h
  · exact Standard.models_CTSnd.models_set h
  · rw [Set.mem_singleton_iff.mp h]
    exact Standard3.models_regAx

theorem base_equiv : base ≊ rigidityTheory := by
  apply Entailment.Equiv.antisymm
  constructor
  · apply weakerThan_of_axioms
    rintro σ (h | h)
    · exact (weakerThan_iff.mp (Entailment.Axiomatized.le_of_subset
        (show CT0 ⊆ rigidityTheory from Set.subset_union_left)))
        (weakerThan_iff.mp CTSnd_equiv_CT0.le (by_axm _ h))
    · exact by_axm _ (Or.inr h)
  · apply weakerThan_of_axioms
    rintro σ (h | h)
    · exact (weakerThan_iff.mp (Entailment.Axiomatized.le_of_subset
        (show CTSnd ⊆ base from Set.subset_union_left)))
        (weakerThan_iff.mp CTSnd_equiv_CT0.symm.le (by_axm _ h))
    · exact by_axm _ (Or.inr h)

end
end PropSnd.NumeralRule.NativeExpanded
