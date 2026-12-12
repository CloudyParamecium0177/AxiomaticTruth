import PropSnd.Definability.Minimal
import PropSnd.Definability.StandardSyntax
import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Coding

/-! # An arithmetic guard for canonical one-variable formulas

Foundation's internal semiformula test bounds the de Bruijn slots but
also permits a separate alphabet of free variables. The shift guard excludes
that alphabet on standard codes. -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- The intended arithmetic domain of one-variable formula codes. -/
def CanonicalUnary (p : M) : Prop :=
  IsSemiformula ℒₒᵣ 1 p ∧ Bootstrapping.shift ℒₒᵣ p = p

noncomputable def canonicalUnaryFormula : FirstOrder.Semisentence ℒₒᵣ 1 :=
  “p. !(isSemiformula ℒₒᵣ).sigma 1 p ∧ !(shiftGraph ℒₒᵣ) p p”

theorem canonicalUnaryFormula_spec (p : M) :
    FirstOrder.Semiformula.Evalbm M ![p] canonicalUnaryFormula ↔ CanonicalUnary p := by
  simp [canonicalUnaryFormula, CanonicalUnary, Eq.comm]

theorem canonicalUnary_standardCode (φ : FirstOrder.Semisentence ℒₒᵣ 1) :
    CanonicalUnary (standardCode M φ) := by
  change IsSemiformula ℒₒᵣ 1 (standardCode M φ) ∧
    Bootstrapping.shift ℒₒᵣ (standardCode M φ) = standardCode M φ
  change IsSemiformula ℒₒᵣ 1 ((Encodable.encode φ : ℕ) : M) ∧
    Bootstrapping.shift ℒₒᵣ ((Encodable.encode φ : ℕ) : M) = (Encodable.encode φ : M)
  rw [← Sentence.quote_eq_encode (V := M) φ]
  constructor
  · exact Sentence.quote_isSemiformul₁ φ
  · rw [Sentence.quote_def (V := M) φ]
    rw [← FirstOrder.Semiformula.quote_shift (V := M) (Rewriting.emb φ : SyntacticSemiformula ℒₒᵣ 1)]
    rw [standardEmb_shift φ]

theorem canonicalUnary_decodeNat {n : ℕ} (h : CanonicalUnary (n : M)) :
    ∃ φ : FirstOrder.Semisentence ℒₒᵣ 1, standardCode M φ = (n : M) := by
  have hSem : IsSemiformula ℒₒᵣ 1 n := by
    have A := Defined.shigmaOne_absolute M
      (IsSemiformula.defined (L := ℒₒᵣ) (V := ℕ))
      (IsSemiformula.defined (L := ℒₒᵣ) (V := M)) ![1,n]
    apply A.mpr
    simpa using h.1
  have hShift : Bootstrapping.shift ℒₒᵣ n = n := by
    have s := DefinedFunction.shigmaOne_absolute_func M
      (shift.defined (L := ℒₒᵣ) (V := ℕ)) (shift.defined (L := ℒₒᵣ) (V := M)) ![n]
    apply Nat.cast_injective (R := M)
    simpa using (show ((Bootstrapping.shift ℒₒᵣ n : ℕ) : M) =
      Bootstrapping.shift ℒₒᵣ (n : M) by simpa using s).trans h.2
  obtain ⟨F, hF⟩ := IsSemiformula.sound hSem
  have hfix : Rewriting.shift F = F := by
    apply (FirstOrder.Semiformula.quote_inj_iff (V := ℕ)
      (φ₁ := Rewriting.shift F) (φ₂ := F)).mp
    rw [FirstOrder.Semiformula.quote_shift (V := ℕ) F, hF, hShift]
  have hfree := noFreeFormula_of_shift F hfix
  refine ⟨F.toEmpty hfree, ?_⟩
  have q : (⌜F.toEmpty hfree⌝ : ℕ) = n := by
    rw [Sentence.quote_def (V := ℕ) (F.toEmpty hfree), FirstOrder.Semiformula.emb_toEmpty, hF]
  rw [standardCode, ← Sentence.quote_eq_encode (V := M) (F.toEmpty hfree),
    ← Sentence.coe_quote_eq_quote (V := M) (F.toEmpty hfree), q]

end PropSnd.Definability
