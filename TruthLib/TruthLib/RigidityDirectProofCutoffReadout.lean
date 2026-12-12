import TruthLib.RigidityNativeDirectProofMatrix

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
attribute [local irreducible] directProofRow

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem directProofMatrix_packed (ax : 𝚺ᴬ₀.Semisentence 2) (d S B p : V) :
    (V ⊧/![⟪S,B⟫,d,p] (nativeDirectProofMatrix ax).val) ↔
      d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {p} ∧
        ∀ i ∈ S, ∃ K < B, V ⊧/![K,i,S] (directProofRow ax).val := by
  have num0 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x
      (Semiterm.Operator.numeral ℒₒᵣ 0).term = 0 := by rfl
  have single : (insert p 0 : V) = {p} := by
    apply mem_ext
    intro z
    simp [← emptyset_def]
  simp [nativeDirectProofMatrix,Semiformula.Evalb,Semiterm.Operator.val,num0,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def,single]
  intro _
  constructor
  · rintro ⟨⟨hb,hf⟩,h⟩
    exact ⟨hf ▸ hb,hf.symm,fun i hi => h i (lt_of_mem hi) hi⟩
  · rintro ⟨hb,hf,h⟩
    exact ⟨⟨hf ▸ hb,hf.symm⟩,fun i _ hi => h i hi⟩

#print axioms directProofMatrix_packed
end TruthLib.RigidityFullReflection
