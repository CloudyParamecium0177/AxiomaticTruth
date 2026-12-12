import TruthLib.PAStandardDisquotation
import TruthLib.ModernBoundScope

/-! # Semantic correctness of Foundation's PA axiom recognizer -/
namespace TruthLib.PAAxiomValidity
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PAStandardDisquotation (LocalClauses)
open PAInductionTruth (TraceInduction)
open FirstOrderReflection (universalBoundClosure universalBoundClosure_truth)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem implies_truth {T : M → Prop} (cl : LocalClauses T)
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬T p))
    {p q : M} (hp : (ℒₒᵣ).IsSentence p) (hq : (ℒₒᵣ).IsSentence q) :
    T (imp ℒₒᵣ p q) ↔ (T p → T q) := by
  rw [imp, cl.or (Language.IsSemisentence.neg_iff.mpr hp) hq, negT hp]
  tauto

private theorem iff_truth {T : M → Prop} (cl : LocalClauses T)
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬T p))
    {p q : M} (hp : (ℒₒᵣ).IsSentence p) (hq : (ℒₒᵣ).IsSentence q) :
    T (Bootstrapping.iff ℒₒᵣ p q) ↔ (T p ↔ T q) := by
  rw [Bootstrapping.iff,
    cl.and (Language.IsSemisentence.imp_iff.mpr ⟨hp,hq⟩)
      (Language.IsSemisentence.imp_iff.mpr ⟨hq,hp⟩),
    implies_truth cl negT hp hq, implies_truth cl negT hq hp]
  tauto

/-- Every actual PA axiom recognized in the model is true, including those
with nonstandard induction matrices and nonstandard prefix lengths.
The truth induction premise is coded trace induction; no derivation
soundness or reflection axiom is assumed here. -/
theorem pa_axiom_true {T : M → Prop} (cl : LocalClauses T)
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬T p))
    (reg : ∀ {K t u : M}, (ℒₒᵣ).IsSemisentence 1 K →
      (ℒₒᵣ).IsClosedSemiterm 0 t → (ℒₒᵣ).IsClosedSemiterm 0 u →
      termVal (0 : M) t = termVal (0 : M) u →
      (T (substs1 ℒₒᵣ t K) ↔ T (substs1 ℒₒᵣ u K)))
    (ind : TraceInduction T) {p : M} (hp : p ∈ 𝗣𝗔.Δ₁Class) : T p := by
  rcases Peano.mem_Δ₁Class_iff.mp hp with hp | hp
  · exact PAStandardDisquotation.paminus_internal_true cl hp
  · let closure (p n : M) := universalBoundClosure n p
    have : 𝚺ᴬ₁-Function₂ closure := by unfold closure; definability
    apply PAAxiomPrefixes.inductionR_truth_of_arithmetic_closure ind
      (implies_truth cl negT) cl.all (PAInductionTruth.zeroStep_of_REG reg) closure ?_ hp
    intro q n hq
    have hlt : ∀ a b : M,
        T (Bootstrapping.Arithmetic.qqNLT (Bootstrapping.Arithmetic.numeral a)
          (Bootstrapping.Arithmetic.numeral b)) ↔ ¬a < b := by
      intro a b
      simpa using (cl.nlt (Language.IsClosedSemiterm.numeral 0 a)
        (Language.IsClosedSemiterm.numeral 0 b))
    exact universalBoundClosure_truth ind cl.top cl.bot cl.or negT (iff_truth cl negT) cl.all hlt hq

/-- The recognizer's output is genuinely sentence-typed, so assigning
free-variable values has no effect on any recognized PA axiom. -/
theorem pa_axiom_sentence {p : M} (hp : p ∈ 𝗣𝗔.Δ₁Class) :
    (ℒₒᵣ).IsSentence p := by
  rcases Peano.mem_Δ₁Class_iff.mp hp with hp | hp
  · obtain ⟨σ, _, rfl⟩ := (mem_peanoMinus_Δ₁Class_iff p).mp hp
    exact .quote σ
  · exact PAAxiomPrefixes.inductionR_sentence hp

theorem pa_axiom_assignment_code {p : M} (hp : p ∈ 𝗣𝗔.Δ₁Class) (env : M) :
    fvAssign env p = p :=
  fvAssign_eq_self (pa_axiom_sentence hp)

end TruthLib.PAAxiomValidity
