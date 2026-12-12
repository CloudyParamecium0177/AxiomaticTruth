import TruthLib.RigidityNativeConcatCertificate

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] concatCertificate

def nativeFvarVecCertificate : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C B n y. :⟪n,y⟫:∈ C ∧
    ∀ r < C, r ∈ C → ∃ i <⁺ r, ∃ z <⁺ r, !pairDef r i z ∧
      ((i = 0 ∧ z = 0) ∨ ∃ j < i, j + 1 = i ∧ ∃ u < C, :⟪j,u⟫:∈ C ∧ ∃ a < B, ∃ K < B, !qqFvarDef a j ∧ !concatCertificate K a u z)”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem nativeFvarVecCertificate_eval (C B n y : V) :
    (V ⊧/![C,B,n,y] nativeFvarVecCertificate.val) ↔
    ⟪n,y⟫ ∈ C ∧
      (∀ i z : V, ⟪i,z⟫ ∈ C → ((i = 0 ∧ z = 0) ∨
        ∃ j < i, j + 1 = i ∧ ∃ u < C, ⟪j,u⟫ ∈ C ∧ ∃ a < B, ∃ K < B, a = ^&j ∧ V ⊧/![K,a,u,z] concatCertificate.val)) ∧
      (∀ r ∈ C, ∃ i z : V, r = ⟪i,z⟫) := by
  simp [nativeFvarVecCertificate,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]
  intro _
  constructor
  · intro h
    refine ⟨fun i z hi => ?_,fun r hr => ?_⟩
    · obtain ⟨j,_,u,_,e,h⟩ := h _ (lt_of_mem hi) hi
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp e
      exact h
    · obtain ⟨i,_,z,_,e,_⟩ := h r (lt_of_mem hr) hr
      exact ⟨i,z,e⟩
  · rintro ⟨h,e⟩ r _ hr
    obtain ⟨i,z,rfl⟩ := e r hr
    exact ⟨i,by simp,z,by simp,rfl,h i z hr⟩


noncomputable def fvarStepBoundDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “j B. ∃ a < B, !qqFvarDef a j ∧ ∃ K < B, ∃ u, !fvarVecDef u j ∧
    ∃ z, !fvarVecDef z (j+1) ∧ !concatCertificate K a u z”

private theorem fvarStepBound_eval (j B : V) :
    (V ⊧/![j,B] fvarStepBoundDef.val) ↔
      (^&j : V) < B ∧ ∃ K < B,
        V ⊧/![K,^&j,fvarVec j,fvarVec (j+1)] concatCertificate.val := by
  have num1 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x
      (Semiterm.Operator.numeral ℒₒᵣ 1).term = 1 := by rfl
  simp [fvarStepBoundDef,Semiformula.Evalb,Semiterm.Operator.val,
    Semiterm.Operator.Add.term_eq,FirstOrder.Semiterm.val_func,num1,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]

theorem nativeFvarVecCertificate_iff (n y : V) :
    (∃ C B : V, V ⊧/![C,B,n,y] nativeFvarVecCertificate.val) ↔ y = fvarVec n := by
  constructor
  · rintro ⟨C,B,hC⟩
    obtain ⟨hm,hr,_⟩ := (nativeFvarVecCertificate_eval _ _ _ _).mp hC
    have H (i : V) : ∀ z : V, ⟪i,z⟫ ∈ C → z = fvarVec i := by
      induction i using ISigma1.pi1_order_induction
      · definability
      case ind i ih =>
        intro z h
        rcases hr i z h with ⟨rfl,rfl⟩ | ⟨j,hj,rfl,u,_,hm,a,_,K,_,rfl,hh⟩
        · simp
        · rw [fvarVec_succ,← ih j hj u hm]
          exact (concatCertificate_iff _ _ _).mp ⟨K,hh⟩
    exact H n y hm
  · rintro rfl
    let W := fun j B : V => (^&j : V) < B ∧ ∃ K < B,
      V ⊧/![K,^&j,fvarVec j,fvarVec (j+1)] concatCertificate.val
    have hW : 𝚺ᴬ₁.DefinableRel W :=
      (show 𝚺ᴬ₁-Relation[V] W via fvarStepBoundDef from .mk fun v => by
        simpa only [W, ← Matrix.fun_eq_vec_two v] using fvarStepBound_eval (v 0) (v 1)).to_definable
    obtain ⟨D,hD⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hW n (fun j _ => by
      obtain ⟨K,hK⟩ := (concatCertificate_iff (^&j) (fvarVec j) (fvarVec (j+1))).mpr (fvarVec_succ j)
      exact ⟨max (^&j : V) K + 1,(le_max_left ..).trans_lt (lt_add_one _),
        K,(le_max_right ..).trans_lt (lt_add_one _),hK⟩)
    let R := fun i r : V => r = ⟪i,fvarVec i⟫
    have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
    obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
      (n+1) (fun _ _ => ⟨_,rfl⟩)
    let P := fun r : V => ∃ i ≤ n, r = ⟪i,fvarVec i⟫
    have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
    obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨B,by
      rintro r ⟨i,hi,rfl⟩
      obtain ⟨j,hj,h⟩ := hB i (lt_succ_iff_le.mpr hi)
      exact h ▸ hj⟩).exists
    refine ⟨C,D,(nativeFvarVecCertificate_eval _ _ _ _).mpr
      ⟨(hC _).mpr ⟨n,le_rfl,rfl⟩,?_,?_⟩⟩
    · intro i z h
      obtain ⟨q,hq,he⟩ := (hC _).mp h
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
      rcases zero_or_succ i with rfl | ⟨j,rfl⟩
      · exact Or.inl ⟨rfl,fvarVec_zero⟩
      · have e : ⟪j,fvarVec j⟫ ∈ C :=
          (hC _).mpr ⟨j,(lt_add_one j).le.trans hq,rfl⟩
        obtain ⟨H,hH,ha,K,hK,h⟩ := hD j (lt_iff_succ_le.mpr hq)
        exact Or.inr ⟨j,lt_add_one _,rfl,_,(le_pair_right _ _).trans_lt (lt_of_mem e),e,
          _,ha.trans hH,K,hK.trans hH,rfl,h⟩
    · intro r hr
      obtain ⟨i,_,e⟩ := (hC _).mp hr
      exact ⟨i,fvarVec i,e⟩

#print axioms nativeFvarVecCertificate_iff
end
end TruthLib.RigidityFullReflection
