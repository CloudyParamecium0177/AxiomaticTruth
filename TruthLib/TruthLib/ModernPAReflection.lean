import TruthLib.PAAxiomValidity
import TruthLib.ModernDerivationTrace
import TruthLib.ModernRuleReadout
import TruthLib.PAConsistencyBridge

namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PAInductionTruth (TraceInduction)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem pa_axiom_closed {p : M} (hp : p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class) :
    (ℒₒᵣ).IsSentence p := by
  rcases Peano.mem_Δ₁Class_iff.mp hp with hm | hi
  · obtain ⟨φ, _, rfl⟩ := (mem_peanoMinus_Δ₁Class_iff p).mp hm
    exact Language.IsSemisentence.quote φ
  · obtain ⟨m, _, p, _, rfl, hf, hs, hn, _, _, _, _, _⟩ := hi
    have hclose : (ℒₒᵣ).IsSemisentence m p := .of_shift_eq (hn ▸ hf.isSemiformula) hs
    apply Language.IsSemisentence.of_shift_eq
    · exact IsSemiformula.qqAlls (by simpa using hclose.isSemiformula)
    · rw [shift_qqAlls hclose.isSemiformula.isUFormula, hclose.shift_eq]

/-- Combines the checked first-order rules and actual PA axiom truth.
The one outstanding construction here is the sentence reader `G` for
free-variable sequents, not an assumed soundness or reflection conclusion. -/
theorem PA_reflects_of_sequent_sentence {T : M → Prop}
    (ind : TraceInduction T)
    (atoms : PAStandardDisquotation.LocalClauses T)
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (reg : ∀ {p t u : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (ℒₒᵣ).IsClosedSemiterm 0 t → (ℒₒᵣ).IsClosedSemiterm 0 u →
      termVal (0 : M) t = termVal (0 : M) u →
      (T (substs1 ℒₒᵣ t p) ↔ T (substs1 ℒₒᵣ u p)))
    (G : M → M) [𝚺ᴬ₁-Function₁ G]
    (gSent : ∀ s, IsFormulaSet ℒₒᵣ s → (ℒₒᵣ).IsSentence (G s))
    (gTruth : ∀ s, IsFormulaSet ℒₒᵣ s →
      (T (G s) ↔ ∀ f, SeqSat (fun p e => T (fvAssign e p)) s f))
    {p : M} (hp : (ℒₒᵣ).IsSentence p) (proof : Provable 𝗣𝗔 p) : T p := by
  let cl : LocalSentenceReadout T :=
    ⟨atoms.top,atoms.bot,negT,atoms.and,atoms.or,atoms.all,atoms.ex,reg⟩
  have hAx : ∀ q ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class, ∀ e, T (fvAssign e q) := by
    intro q hq e
    rw [fvAssign_eq_self (pa_axiom_closed hq)]
    exact PAAxiomValidity.pa_axiom_true atoms negT reg ind hq
  exact provable_true_of_sequent_sentence ind atoms.bot atoms.top atoms.or negT
    (cl.ruleReadout hAx) G gSent gTruth hp proof

end TruthLib.FirstOrderReflection
