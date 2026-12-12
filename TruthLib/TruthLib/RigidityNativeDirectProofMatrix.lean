import TruthLib.RigidityNativeDirectProofRow

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] directProofRow

def nativeDirectProofMatrix (ax : 𝚺ᴬ₀.Semisentence 2) : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “w d p. ∃ S <⁺ w, ∃ B <⁺ w, !pairDef w S B ∧
    d ∈ S ∧ (∃ F < B, !fstIdxDef F d ∧ !insertDef F p 0) ∧
      ∀ i < S, i ∈ S → ∃ K < B, !(directProofRow ax) K i S”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem directProofMatrix_eval (ax : 𝚺ᴬ₀.Semisentence 2) (w d p : V) :
    (V ⊧/![w,d,p] (nativeDirectProofMatrix ax).val) ↔
      ∃ S B : V, w = ⟪S,B⟫ ∧ d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {p} ∧
        (∀ i ∈ S, ∃ K < B, V ⊧/![K,i,S] (directProofRow ax).val) := by
  have num0 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x
      (Semiterm.Operator.numeral ℒₒᵣ 0).term = 0 := by rfl
  simp [nativeDirectProofMatrix,Semiformula.Evalb,Semiterm.Operator.val,num0,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]
  have single : (insert p 0 : V) = {p} := by
    apply mem_ext
    intro z
    simp [← emptyset_def]
  constructor
  · rintro ⟨S,_,B,_,rfl,hd,⟨hF,he⟩,h⟩
    exact ⟨S,B,rfl,hd,he ▸ hF,by simpa only [single] using he.symm,fun i hi => h i (lt_of_mem hi) hi⟩
  · rintro ⟨S,B,rfl,hd,hF,he,h⟩
    have e : (insert p 0 : V) = fstIdx d := by simpa only [single] using he.symm
    exact ⟨S,by simp,B,by simp,rfl,hd,⟨e.symm ▸ hF,e⟩,fun i _ hi => h i hi⟩

def directProofRowBoundDef (ax : 𝚺ᴬ₀.Semisentence 2) : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “S i K. i ∈ S → !(directProofRow ax) K i S”

private theorem directProofRowBound_eval (ax : 𝚺ᴬ₀.Semisentence 2) (S i K : V) :
    (V ⊧/![S,i,K] (directProofRowBoundDef ax).val) ↔
      (i ∈ S → V ⊧/![K,i,S] (directProofRow ax).val) := by
  simp [directProofRowBoundDef,Semiformula.Evalb]

theorem nativeDirectProofMatrix_exact (T : ArithmeticTheory) [T.Δ₁]
    (ax : 𝚺ᴬ₀.Semisentence 2)
    (hAx : ∀ p : V, (∃ w : V, V ⊧/![w,p] ax.val) ↔ p ∈ T.Δ₁Class)
    (d p : V) :
    (∃ w : V, V ⊧/![w,d,p] (nativeDirectProofMatrix ax).val) ↔ Proof T d p := by
  rw [← nativeProofWindow_exact T]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨S,_,_,hd,_,he,h⟩ := (directProofMatrix_eval ax _ _ _).mp hw
    refine ⟨S,he,hd,fun i hi => ?_⟩
    obtain ⟨K,_,hK⟩ := h i hi
    exact directProofRow_sound T ax (fun w j e => (hAx j).mp ⟨w,e⟩) K i S hK
  · rintro ⟨S,he,hd,h⟩
    have hh (i : V) (hi : i ∈ S) : ∃ K : V, V ⊧/![K,i,S] (directProofRow ax).val :=
      directProofRow_complete T ax (fun p hp => (hAx p).mpr hp) i S (h i hi) (fun j hj => (h j hj).1)
    let R := fun i K : V => i ∈ S → V ⊧/![K,i,S] (directProofRow ax).val
    have hR₀ : 𝚺ᴬ₀-Relation₃[V] (fun S i K : V => i ∈ S → V ⊧/![K,i,S] (directProofRow ax).val)
        via (directProofRowBoundDef ax) := .mk fun v => by
      simpa only [← Matrix.fun_eq_vec_three v] using directProofRowBound_eval ax (v 0) (v 1) (v 2)
    have hR₁ : 𝚺ᴬ₁.DefinableRel₃ (fun S i K : V => i ∈ S → V ⊧/![K,i,S] (directProofRow ax).val) :=
       hR₀.to_definable.of_zero
    have hR : 𝚺ᴬ₁.DefinableRel R := hR₁.comp (f₁ := fun _ => S) (by definability)
      (f₂ := fun q => q 0) (by definability) (f₃ := fun q => q 1) (by definability)
    obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR S (fun i _ => by
      by_cases hi : i ∈ S
      · obtain ⟨K,hK⟩ := hh i hi
        exact ⟨K,fun _ => hK⟩
      · exact ⟨0,fun e => (hi e).elim⟩)
    let E := max (fstIdx d) B + 1
    refine ⟨⟪S,E⟫,(directProofMatrix_eval ax _ _ _).mpr
      ⟨S,E,rfl,hd,(le_max_left ..).trans_lt (lt_add_one _),he,fun i hi => ?_⟩⟩
    obtain ⟨K,hK,hr⟩ := hB i (lt_of_mem hi)
    exact ⟨K,hK.trans ((le_max_right ..).trans_lt (lt_add_one _)),hr hi⟩

#print axioms nativeDirectProofMatrix_exact
end
end TruthLib.RigidityFullReflection
