import TruthLib.RigidityNativeReflectionTransport
import TruthLib.RigidityCompactPAStart

namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable (A B : ArithmeticTheory) [A.Δ₁] [B.Δ₁]

noncomputable def standardProvabilityImp : ArithmeticSentence :=
  ∀¹ ((provable B).val 🡒 (provable A).val)

theorem standardProvabilityImp_proved
    (h : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V), Provable B p → Provable A p) :
    𝗜𝚺₁ ⊢ standardProvabilityImp A B := by
  apply complete 𝗜𝚺₁
  intro V _ _
  simpa [standardProvabilityImp,models_iff,Semiformula.Evalb] using h V

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (U : ArithmeticTheory) [U.Δ₁] [𝗜𝚺₁ ⪯ U]

theorem nativeProvabilityAtZero_of_allModelImp
    (h : ∀ (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : W), Provable B p → Provable A p) :
    U.internalize V ⊢ nativeProvabilityAtZero B 🡒 nativeProvabilityAtZero A := by
  have hs : U ⊢ standardProvabilityImp A B := WeakerThan.pbl (standardProvabilityImp_proved A B h)
  have hi : U.internalize V ⊢ (⌜standardProvabilityImp A B⌝ : Formula V ℒₒᵣ) :=
    (tprovable_tquote_iff_provable_quote_sentence).mpr (internalize_provability hs)
  have hi' : U.internalize V ⊢ ∀¹ ((⌜(provable B).val⌝ : Semiformula V ℒₒᵣ 1) 🡒 ⌜(provable A).val⌝) := by
    simpa only [standardProvabilityImp, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply] using hi
  simpa [nativeProvabilityAtZero] using TProof.specialize! hi' (Semiterm.fvar 0)

end

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (A : ArithmeticTheory) [A.Δ₁]

private theorem undoReflectShift {k q : V} (hq : (ℒₒᵣ).IsSemisentence k q) :
    subst ℒₒᵣ (numeral 0 ∷ bvarVec 0 k) (subst ℒₒᵣ (bvarVec 1 k) q) = q := by
  have h₁ : IsSemitermVec ℒₒᵣ k (k+1) (bvarVec 1 k) :=
    IsSemitermVec.bvarVec (by rw [add_comm])
  have h₂ : IsSemitermVec ℒₒᵣ (k+1) k (numeral 0 ∷ bvarVec 0 k) := by
    have h₀ : IsSemitermVec ℒₒᵣ k k (bvarVec 0 k) := IsSemitermVec.bvarVec (by simp)
    simp [h₀]
  rw [substs_substs hq.isSemiformula h₂ h₁]
  have hv : termSubstVec ℒₒᵣ k (numeral 0 ∷ bvarVec 0 k) (bvarVec 1 k) = bvarVec 0 k := by
    apply nth_ext' k
    · simp [h₁.isUTerm]
    · simp
    · intro i hi
      rw [nth_termSubstVec h₁.isUTerm hi,nth_bvarVec 1 k i hi,termSubst_bvar,
        add_comm (1 : V) i,nth_adjoin_succ,nth_bvarVec 0 k i hi]
  rw [hv]
  have hb : IsSemitermVec ℒₒᵣ k k (bvarVec 0 k) := IsSemitermVec.bvarVec (by simp)
  exact subst_eq_self hq.isSemiformula hb (fun i hi => by simp [nth_bvarVec 0 k i hi])

theorem nativeFullReflection_all (k q : V) (hq : (ℒₒᵣ).IsSemisentence k q) :
    UniformReflectionR A (fun _ => True) (uniformReflectionCode A k q) := by
  have leK : k ≤ uniformReflectionCode A k q := index_le_qqAlls _ _
  exact ⟨k,leK,_,le_uniformReflectionCode A k q,q, (undoReflectShift hq).symm,hq,trivial,rfl⟩

end

#print axioms nativeProvabilityAtZero_of_allModelImp
#print axioms nativeFullReflection_all
end TruthLib.RigidityFullReflection
