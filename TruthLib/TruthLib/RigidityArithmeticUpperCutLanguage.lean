import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! Native language for the second theory in Łełyk §5.6. Its new cutoff
constant and satisfaction relation are genuine additional symbols.
Arithmetic symbol indices are unchanged, so the bound axioms use
literal numerals of the source's native arithmetic coding. -/
namespace TruthLib.RigidityArithmeticUpper
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace CutLanguage
inductive ExtraFunc : ℕ → Type
  | cutoff : ExtraFunc 0

inductive ExtraRel : ℕ → Type
  | sat : ExtraRel 2

def extras : Language := ⟨ExtraFunc, ExtraRel⟩
abbrev L : Language := (ℒₒᵣ).add extras

instance : L.Encodable where
  func k := {
    encode := fun f => match f with
      | .inl f => Encodable.encode f
      | .inr _ => 2
    decode := fun c => match k, c with
      | 0, 2 => some (.inr .cutoff)
      | k, c => (Encodable.decode (α := (ℒₒᵣ).Func k) c).map Sum.inl
    encodek := by rintro (f | f) <;> cases f <;> rfl }
  rel k := {
    encode := fun r => match r with
      | .inl r => Encodable.encode r
      | .inr _ => 2
    decode := fun c => match k,c with
      | 2, 2 => some (.inr .sat)
      | k,c => (Encodable.decode (α := (ℒₒᵣ).Rel k) c).map Sum.inl
    encodek := by rintro (r | r) <;> cases r <;> rfl }

private theorem funcRange (k i : ℕ) :
    i ∈ Set.range (Encodable.encode : L.Func k → ℕ) ↔
      (k = 0 ∧ i = 0) ∨ (k = 0 ∧ i = 1) ∨
      (k = 2 ∧ i = 0) ∨ (k = 2 ∧ i = 1) ∨ (k = 0 ∧ i = 2) := by
  constructor
  · rintro ⟨f | f,rfl⟩ <;> cases f <;> decide
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨.inl .zero,rfl⟩
    · exact ⟨.inl .one,rfl⟩
    · exact ⟨.inl .add,rfl⟩
    · exact ⟨.inl .mul,rfl⟩
    · exact ⟨.inr .cutoff,rfl⟩

private theorem relRange (k i : ℕ) :
    i ∈ Set.range (Encodable.encode : L.Rel k → ℕ) ↔
      (k = 2 ∧ i = 0) ∨ (k = 2 ∧ i = 1) ∨ (k = 2 ∧ i = 2) := by
  constructor
  · rintro ⟨r | r,rfl⟩ <;> cases r <;> decide
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨.inl .eq,rfl⟩
    · exact ⟨.inl .lt,rfl⟩
    · exact ⟨.inr .sat,rfl⟩

instance : L.LORDefinable where
  func := .mkSigma “k f. (k = 0 ∧ f = 0) ∨ (k = 0 ∧ f = 1) ∨ (k = 2 ∧ f = 0) ∨ (k = 2 ∧ f = 1) ∨ (k = 0 ∧ f = 2)”
  rel := .mkSigma “k r. (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1) ∨ (k = 2 ∧ r = 2)”
  func_iff {k c} := by simpa [models_iff] using! funcRange k c
  rel_iff {k c} := by simpa [models_iff] using! relRange k c

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def cutoffTerm : M := qqFunc 0 2 0

noncomputable def aboveOld (a : M) : M :=
  qqRel 2 1 ?[numeral a,cutoffTerm]

private lemma func0 (i : M) : L.IsFunc 0 i ↔ i = 0 ∨ i = 1 ∨ i = 2 := by
  simp [Language.IsFunc, Language.isFunc, Language.LORDefinable.func]

private lemma func2 (i : M) : L.IsFunc 2 i ↔ i = 0 ∨ i = 1 := by
  simp [Language.IsFunc, Language.isFunc, Language.LORDefinable.func]

private lemma zeroI : zeroIndex = 0 := rfl
private lemma oneI : oneIndex = 1 := rfl
private lemma addI : addIndex = 0 := rfl

private lemma relLT : L.IsRel 2 (1 : M) := by
  simp [Language.IsRel, Language.isRel, Language.LORDefinable.rel]

theorem cutoff_wellFormed : IsTerm L (cutoffTerm : M) := by
  simp [cutoffTerm,func0]

theorem numeral_wellFormed (a : M) : IsTerm L (numeral a) := by
  have H (x : M) : IsTerm L (Numeral.numeralAux x) := by
    induction x using ISigma1.sigma1_succ_induction
    · definability
    case zero =>
      rw [Numeral.numeralAux_zero,qqOne_eq_qqFunc]
      simp [func0,oneI]
    case succ x ih =>
      rw [Numeral.numeralAux_succ]
      simp [qqAdd,func2,addI,ih,qqOne_eq_qqFunc,func0,oneI]
  by_cases h : a = 0
  · simp [h,qqZero_eq_qqFunc,func0,zeroI]
  · simp [numeral,h,H]

theorem aboveOld_wellFormed (a : M) : IsFormula L (aboveOld a) := by
  simp [aboveOld,relLT,cutoff_wellFormed,numeral_wellFormed]

private theorem cutoff_shift : termShift L cutoffTerm = (cutoffTerm : M) := by
  simp [cutoffTerm,func0]

private theorem numeral_shift (a : M) : termShift L (numeral a) = numeral a := by
  have H (x : M) : termShift L (Numeral.numeralAux x) = Numeral.numeralAux x := by
    induction x using ISigma1.sigma1_succ_induction
    · definability
    case zero =>
      rw [Numeral.numeralAux_zero,qqOne_eq_qqFunc]
      simp [func0,oneI]
    case succ x ih =>
      have hx : IsUTerm L (Numeral.numeralAux x) := by
        have h := numeral_wellFormed (x + 1)
        have e : numeral (x + 1) = Numeral.numeralAux x := by
          simp [numeral]
        rw [e] at h
        exact h.isUTerm
      rw [Numeral.numeralAux_succ]
      have hone : IsUTerm L (𝟏 : M) := by rw [qqOne_eq_qqFunc]; simp [func0,oneI]
      have hone' : termShift L (𝟏 : M) = 𝟏 := by rw [qqOne_eq_qqFunc]; simp [func0,oneI]
      simp [qqAdd,func2,addI,hx,hone,hone',ih]
  by_cases h : a = 0
  · simp [h,qqZero_eq_qqFunc,func0,zeroI]
  · simp [numeral,h,H]

theorem aboveOld_sentence (a : M) : L.IsSentence (aboveOld a) := by
  apply Language.IsSemisentence.of_shift_eq (aboveOld_wellFormed a)
  simp [aboveOld,relLT,(numeral_wellFormed a).isUTerm,
    (cutoff_wellFormed (M := M)).isUTerm,cutoff_shift,numeral_shift]

theorem lt_aboveOld (a : M) : a < aboveOld a := by
  have ha : numeral a < aboveOld a := by
    simpa [aboveOld] using
      (nth_lt_qqRel_of_lt (i := (0 : M)) (k := 2) (r := 1)
        (v := ?[numeral a,cutoffTerm]) (by simp))
  exact (le_numeral_self a).trans_lt ha

instance aboveOld_definable : 𝚺ᴬ₁-Function₁ (aboveOld : M → M) := by
  unfold aboveOld cutoffTerm
  definability

/-- Recognition of the extra family by the literal extended-language
syntax, not by testing the variable inequality in the source model. -/
def aboveOldAxiom (p : M) : Prop := ∃ a < p, aboveOld a = p

theorem aboveOldAxiom_iff (p : M) : aboveOldAxiom p ↔ ∃ a, aboveOld a = p := by
  refine ⟨fun ⟨a, _, h⟩ => ⟨a,h⟩, ?_⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,lt_aboveOld a,rfl⟩

instance aboveOldAxiom_definable : 𝚺ᴬ₁-Predicate (aboveOldAxiom : M → Prop) := by
  unfold aboveOldAxiom
  definability

/-- Every internally finite set of actual above-old sentence codes is
bounded by a single source-model value. No metalevel finite set
is used to choose the value. -/
theorem aboveOld_fragment_bound (f : M) :
    ∃ b : M, ∀ a : M, aboveOld a ∈ f → a < b := by
  exact ⟨f,fun a h => (lt_aboveOld a).trans (lt_of_mem h)⟩

end CutLanguage
end TruthLib.RigidityArithmeticUpper
