import TruthLib.RigidityCompactPAStart
import TruthLib.RigidityNativeSingleNumeralSubst

namespace TruthLib.RigidityFullReflection.RigidityCompactStages
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] nativeSingleNumeralSubst scopedFormulaCertificate nativeDirectProofMatrix

def compactPAAxiomCertificate : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “R p. !(compactQuoteList nativePAMinusList) p ∨ !nativePAInductionCertificate R p”

private theorem compactMinusEq {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V) :
    (V ⊧/![p] (compactQuoteList nativePAMinusList).val) ↔ p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class := by
  rw [compactQuoteList_exact,mem_peanoMinus_Δ₁Class_iff]
  simp only [nativePAMinusList_exact]

attribute [local irreducible] compactQuoteList nativePAInductionCertificate

theorem compactPAAxiomCertificate_exact {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V) :
    (∃ R : V, V ⊧/![R,p] compactPAAxiomCertificate.val) ↔ p ∈ 𝗣𝗔.Δ₁Class := by
  rw [Peano.mem_Δ₁Class_iff,← compactMinusEq,← nativePAInductionCertificate_exact]
  simp [compactPAAxiomCertificate,Semiformula.Evalb]
  constructor
  · rintro ⟨R,h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨R,h⟩
  · rintro (h | ⟨R,h⟩)
    · exact ⟨0,Or.inl h⟩
    · exact ⟨R,Or.inr h⟩

def compactPAInstanceMatrix : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “K p c.
    ∃ n < K, ∃ F < K, ∃ G < K, !scopedFormulaCertificate F G n p ∧
    ∃ N < K, ∃ C < K, ∃ B < K, ∃ y < K, !nativeSingleNumeralSubst N C B c p y ∧
    ∃ d < K, ∃ W < K, !(nativeDirectProofMatrix compactPAAxiomCertificate) W d y”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem boundProofInstance (xs : List V) : ∃ B : V, ∀ x ∈ xs, x < B := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons t xs ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max t B + 1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | he
    · exact (le_max_left ..).trans_lt (lt_add_one _)
    · exact ((hB x he).le.trans (le_max_right ..)).trans_lt (lt_add_one _)

theorem compactPAInstanceMatrix_exact (p c : V) :
    (∃ K : V, V ⊧/![K,p,c] compactPAInstanceMatrix.val) ↔
       Provable 𝗣𝗔 (substNumeral p c) := by
  simp [compactPAInstanceMatrix,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]
  constructor
  · rintro ⟨K,n,_,F,_,G,_,hp,N,_,C,_,B,_,y,_,hy,d,_,W,_,hW⟩
    have hl := (scopedFormulaCertificate_iff n p).mp ⟨F,G,hp⟩
    have e := (nativeSingleNumeralSubst_exact c p y hl.isUFormula).mp ⟨N,C,B,hy⟩
    exact ⟨d,e ▸ (nativeDirectProofMatrix_exact 𝗣𝗔 _ compactPAAxiomCertificate_exact d y).mp ⟨W,hW⟩⟩
  · rintro ⟨d,hd⟩
    have hu : IsUFormula ℒₒᵣ p := by
      by_contra h
      have e : substNumeral p c = 0 := substs_not_uformula h
      have isF := hd.2.isFormulaSet
      rw [hd.1,e] at isF
      exact IsUFormula.not_zero (isF _ (by simp)).isUFormula
    let n := bv ℒₒᵣ p
    let y := substNumeral p c
    have hs : IsSemiformula ℒₒᵣ n p := hu.isSemiformula
    obtain ⟨F,G,hFG⟩ := (scopedFormulaCertificate_iff n p).mpr hs
    obtain ⟨N,C,B,hNCB⟩ := (nativeSingleNumeralSubst_exact c p y hu).mpr rfl
    obtain ⟨W,hW⟩ := (nativeDirectProofMatrix_exact 𝗣𝗔 _ compactPAAxiomCertificate_exact d y).mpr hd
    obtain ⟨K,hK⟩ := boundProofInstance [n,F,G,N,C,B,y,d,W]
    exact ⟨K,n,hK _ (by simp),F,hK _ (by simp),G,hK _ (by simp),hFG,
      N,hK _ (by simp),C,hK _ (by simp),B,hK _ (by simp),y,hK _ (by simp),hNCB,d,hK _ (by simp),
      W,hK _ (by simp),hW⟩

end

def compactPAInstanceCheck : NativePAInstanceCheck where
  matrix := compactPAInstanceMatrix
  exact := compactPAInstanceMatrix_exact

#print axioms compactPAInstanceMatrix_exact
end TruthLib.RigidityFullReflection.RigidityCompactStages
