import TruthLib.Incompleteness

/-! # The exact arithmetic consequence of global PA reflection

The proof predicate, false sentence code, and consistency sentence are those
of the *same* Foundation PA presentation. No equivalence between different
proof encodings is assumed here. -/
namespace TruthLib
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem PA_models_consistency_of_bot_sound (T : M → Prop)
    (reflectBot : Provable 𝗣𝗔 (⌜(⊥ : ArithmeticSentence)⌝ : M) →
      T (⌜(⊥ : ArithmeticSentence)⌝ : M))
    (falseBot : ¬ T (⌜(⊥ : ArithmeticSentence)⌝ : M)) :
    M↓[ℒₒᵣ] ⊧ 𝗣𝗔.consistent.val := by
  apply models_iff.mpr
  apply (consistent.defined (V := M) 𝗣𝗔).mpr
  exact fun p => falseBot (reflectBot p)

/-- Arithmetic conservativity uses the actual relabelling of an arithmetic
sentence into the truth language, not an unverified identification of codes. -/
def ArithmeticallyConservativePA {L : Language} (i : ℒₒᵣ →ᵥ L) (S : Theory L) : Prop :=
  ∀ φ : ArithmeticSentence, (S ⊢ Semiformula.lMap i φ) → 𝗣𝗔 ⊢ φ

theorem not_arithmeticallyConservativePA_of_proves_consistency {L : Language}
    (i : ℒₒᵣ →ᵥ L) (S : Theory L) (hCon : S ⊢ Semiformula.lMap i 𝗣𝗔.consistent.val) :
    ¬ ArithmeticallyConservativePA i S :=
  fun hc => PA_unprovable_consistency (hc _ hCon)

/-- Model-theoretic extraction of a syntactic arithmetic consequence. Every
model is considered in the actual theory's language and then reducted along
the same relabelling used in the conclusion. -/
theorem proves_consistency_of_all_reducts {L : Language}
    (i : ℒₒᵣ →ᵥ L) (S : Theory L)
    (h : ∀ s : Tarski.SmallStruc L, s ⊧* S →
      (s.struc.lMap i).toStruc ⊧ 𝗣𝗔.consistent.val) :
    S ⊢ Semiformula.lMap i 𝗣𝗔.consistent.val := by
  apply Theory.Proof.small_complete
  intro s hs
  exact Semiformula.models_lMap.mpr (h s hs)

end TruthLib
