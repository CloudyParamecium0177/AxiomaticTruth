import TruthLib.RigidityCompactLiteral
import TruthLib.RigidityExplicitPAStart

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Theory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def compactQuoteList : List ArithmeticSentence → 𝚺ᴬ₀.Semisentence 1
  | [] => .mkSigma “p. ⊥”
  | a :: xs => .mkSigma “p. !(RigidityCompactLiteral.quoteGraph a) p ∨ !(compactQuoteList xs) p”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
theorem compactQuoteList_exact (xs : List ArithmeticSentence) (p : V) :
    (V ⊧/![p] (compactQuoteList xs).val) ↔ ∃ a ∈ xs, p = (⌜a⌝ : V) := by
  induction xs with
  | nil => simp [compactQuoteList]
  | cons t ts ih => simp [compactQuoteList,RigidityCompactLiteral.quoteGraph_exact,ih]
end

@[instance_reducible] noncomputable def compactPAMinus : (𝗣𝗔⁻ : ArithmeticTheory).Δ₁ where
  ch := .ofZero (compactQuoteList nativePAMinusList) _
  mem_iff := by
    intro φ
    change (ℕ ⊧/![⌜φ⌝] (compactQuoteList nativePAMinusList).val) ↔ _
    rw [compactQuoteList_exact]
    simp only [nativePAMinusList_exact]
    constructor
    · rintro ⟨a,ha,hq⟩
      have e : (⌜φ⌝ : ℕ) = ⌜(Rewriting.emb a : ArithmeticSemiproposition 0)⌝ :=
        hq.trans (Sentence.quote_def a)
      exact ⟨a,ha,Semiformula.quote_inj_iff.mp e⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a,ha,(Sentence.quote_def _).symm⟩
  isDelta1 := Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
    fun _ _ _ => by intro; rfl

@[instance_reducible] noncomputable def compactPA : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  compactPAMinus.add InductionScheme.delta1_univ

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem compactPAMinus_class (p : V) :
    p ∈ (@Theory.Δ₁Class V _ ℒₒᵣ _ _ 𝗣𝗔⁻ compactPAMinus) ↔ p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class := by
  change (V ⊧/![p] (compactQuoteList nativePAMinusList).val) ↔ _
  rw [compactQuoteList_exact,mem_peanoMinus_Δ₁Class_iff]
  simp only [nativePAMinusList_exact]

theorem compactPA_class (p : V) :
    p ∈ (@Theory.Δ₁Class V _ ℒₒᵣ _ _ 𝗣𝗔 compactPA) ↔ p ∈ 𝗣𝗔.Δ₁Class := by
  rw [Peano.mem_Δ₁Class_iff]
  let : (𝗣𝗔⁻ : ArithmeticTheory).Δ₁ := compactPAMinus
  have h :
      p ∈ (𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ fun _ ↦ True).Δ₁Class ↔
        p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class ∨ InductionR (fun _ => True) p :=
    Δ₁Class.mem_union.trans (.or .rfl
      ((InductionR.defined (hcond := ⟨by simp,fun _ => by simp⟩)).df ![p]))
  exact h.trans (.or (compactPAMinus_class p) .rfl)

#print axioms compactPA_class
end
end TruthLib.RigidityFullReflection
