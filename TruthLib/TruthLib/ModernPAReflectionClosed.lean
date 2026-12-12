import TruthLib.ModernPAReflection
import TruthLib.ModernOpenClosure

namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PAInductionTruth (TraceInduction)
open ModernOpenClosure (closeOpen closeOpen_truth openToBound_welltyped)
open Bootstrapping.Arithmetic (numeral)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem iff_of_clauses {T : M → Prop} (atoms : PAStandardDisquotation.LocalClauses T)
    (n : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    {p q : M} (hp : (ℒₒᵣ).IsSentence p) (hq : (ℒₒᵣ).IsSentence q) :
    T (Bootstrapping.iff ℒₒᵣ p q) ↔ (T p ↔ T q) := by
  rw [Bootstrapping.iff, atoms.and (Language.IsSemisentence.imp_iff.mpr ⟨hp,hq⟩)
    (Language.IsSemisentence.imp_iff.mpr ⟨hq,hp⟩), Bootstrapping.imp, Bootstrapping.imp,
    atoms.or (Language.IsSemisentence.neg_iff.mpr hp) hq,
    atoms.or (Language.IsSemisentence.neg_iff.mpr hq) hp, n hp, n hq]
  tauto

/-- Global reflection for the actual PA checker of the modern Foundation
track, proved from regular numeral compositionality and coded trace
induction alone. It does not import the 4.24 paper's language. -/
theorem PA_reflects_of_regular_trace {T : M → Prop}
    (ind : TraceInduction T)
    (atoms : PAStandardDisquotation.LocalClauses T)
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (reg : ∀ {p t u : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (ℒₒᵣ).IsClosedSemiterm 0 t → (ℒₒᵣ).IsClosedSemiterm 0 u →
      termVal (0 : M) t = termVal (0 : M) u →
      (T (substs1 ℒₒᵣ t p) ↔ T (substs1 ℒₒᵣ u p)))
    {p : M} (hp : (ℒₒᵣ).IsSentence p) (proof : Provable 𝗣𝗔 p) : T p := by
  let G := fun s : M => closeOpen (openSequentCode s)
  have : 𝚺ᴬ₁-Function₁ G := by dsimp [G]; definability
  have nlt : ∀ a b : M, T (Bootstrapping.Arithmetic.qqNLT (numeral a) (numeral b)) ↔ ¬a < b := by
    intro a b
    simpa using atoms.nlt (Language.IsClosedSemiterm.numeral 0 a) (.numeral 0 b)
  apply PA_reflects_of_sequent_sentence ind atoms negT reg G _ _ hp proof
  · intro s hs
    exact ModernOpenClosure.closeOpen_sentence (openSequentCode_isFormula hs)
  · intro s hs
    refine (closeOpen_truth ind atoms.top atoms.bot atoms.or negT (iff_of_clauses atoms negT)
      atoms.all nlt (openSequentCode_isFormula hs)).trans ?_
    exact forall_congr' fun f => openSequentCode_truth ind atoms.bot atoms.or hs f

/-- Exact same-code Con(PA) in the arithmetic reduct, under the displayed
modern truth-theoretic hypotheses, with no soundness premise. -/
theorem PA_consistency_of_regular_trace {T : M → Prop}
    (ind : TraceInduction T)
    (atoms : PAStandardDisquotation.LocalClauses T)
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (reg : ∀ {p t u : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (ℒₒᵣ).IsClosedSemiterm 0 t → (ℒₒᵣ).IsClosedSemiterm 0 u →
      termVal (0 : M) t = termVal (0 : M) u →
      (T (substs1 ℒₒᵣ t p) ↔ T (substs1 ℒₒᵣ u p))) :
    M↓[ℒₒᵣ] ⊧ 𝗣𝗔.consistent.val := by
  apply TruthLib.PA_models_consistency_of_bot_sound T
  · exact PA_reflects_of_regular_trace ind atoms negT reg
      (Language.IsSemisentence.quote (⊥ : ArithmeticSentence))
  · simpa only [Sentence.quote_falsum] using atoms.bot

end TruthLib.FirstOrderReflection
