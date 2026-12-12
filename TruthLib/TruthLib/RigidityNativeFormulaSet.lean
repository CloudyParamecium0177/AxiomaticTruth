import TruthLib.RigidityNativeScopedFormula
import TruthLib.RigidityNativeProofWindow

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] scopedFormulaCertificate

def nativeFormulaSetCertificate : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “K s. ∀ p < s, p ∈ s → ∃ C < K, ∃ B < K, !scopedFormulaCertificate C B 0 p”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem nativeFormulaSetCertificate_eval (K s : V) :
    (V ⊧/![K,s] nativeFormulaSetCertificate.val) ↔
     ∀ p ∈ s, ∃ C < K, ∃ B < K, V ⊧/![C,B,0,p] scopedFormulaCertificate.val := by
  simp [nativeFormulaSetCertificate,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def,Semiterm.Operator.val]
  exact ⟨fun h p hp => h p (lt_of_mem hp) hp,fun h p _ hp => h p hp⟩

noncomputable def formulaBoundWitness : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p K. (!(isSemiformula ℒₒᵣ).pi 0 p) → ∃ C < K, ∃ B < K, !scopedFormulaCertificate C B 0 p”

private theorem formulaBoundWitness_eval (p K : V) :
    (V ⊧/![p,K] formulaBoundWitness.val) ↔
    (IsFormula ℒₒᵣ p → ∃ C < K, ∃ B < K, V ⊧/![C,B,0,p] scopedFormulaCertificate.val) := by
  have num0 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x
      (Semiterm.Operator.numeral ℒₒᵣ 0).term = 0 := by rfl
  simp [formulaBoundWitness,num0,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def,Semiterm.Operator.val]

theorem nativeFormulaSetCertificate_iff (s : V) :
    (∃ K : V, V ⊧/![K,s] nativeFormulaSetCertificate.val) ↔ IsFormulaSet ℒₒᵣ s := by
  constructor
  · rintro ⟨K,h⟩ p hp
    obtain ⟨C,_,B,_,h⟩ := (nativeFormulaSetCertificate_eval _ _).mp h p hp
    exact (scopedFormulaCertificate_iff 0 p).mp ⟨C,B,h⟩
  · intro hs
    let R := fun p K : V => IsFormula ℒₒᵣ p → ∃ C < K, ∃ B < K,
      V ⊧/![C,B,0,p] scopedFormulaCertificate.val
    have hR : 𝚺ᴬ₁.DefinableRel R :=
      (show 𝚺ᴬ₁-Relation[V] R via formulaBoundWitness from .mk fun v => by
        simpa only [R, ← Matrix.fun_eq_vec_two v] using formulaBoundWitness_eval (v 0) (v 1)).to_definable
    obtain ⟨K,hK⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR s (fun p _ => by
      by_cases hp : IsFormula ℒₒᵣ p
      · obtain ⟨C,B,h⟩ := (scopedFormulaCertificate_iff 0 p).mpr hp
        exact ⟨max C B + 1,fun _ => ⟨C,(le_max_left ..).trans_lt (lt_add_one _),
          B,(le_max_right ..).trans_lt (lt_add_one _),h⟩⟩
      · exact ⟨0,fun h => (hp h).elim⟩)
    refine ⟨K,(nativeFormulaSetCertificate_eval _ _).mpr (fun p hp => ?_)⟩
    obtain ⟨D,hD,h⟩ := hK p (lt_of_mem hp)
    obtain ⟨C,hC,B,hB,h⟩ := h (hs p hp)
    exact ⟨C,hC.trans hD,B,hB.trans hD,h⟩

#print axioms nativeFormulaSetCertificate_iff
end
end TruthLib.RigidityFullReflection
