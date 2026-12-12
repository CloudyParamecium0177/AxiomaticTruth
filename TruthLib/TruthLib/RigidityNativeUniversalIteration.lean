import TruthLib.RigidityNativeDirectProofMatrix

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def universalIterationCertificate : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C p n y. :⟪n,y⟫:∈ C ∧
    ∀ r < C, r ∈ C → ∃ i <⁺ r, ∃ z <⁺ r, !pairDef r i z ∧
      ((i = 0 ∧ z = p) ∨ ∃ j < i, j + 1 = i ∧ ∃ u < C, :⟪j,u⟫:∈ C ∧ !qqAllDef z u)”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem universalIterationCertificate_eval (C p n y : V) :
    (V ⊧/![C,p,n,y] universalIterationCertificate.val) ↔
    ⟪n,y⟫ ∈ C ∧
      (∀ i z : V, ⟪i,z⟫ ∈ C → ((i = 0 ∧ z = p) ∨
        ∃ j < i, j + 1 = i ∧ ∃ u < C, ⟪j,u⟫ ∈ C ∧ z = ^∀ u)) ∧
      (∀ r ∈ C, ∃ i z : V, r = ⟪i,z⟫) := by
  simp [universalIterationCertificate,Semiformula.Evalb]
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

theorem universalIterationCertificate_iff (p n y : V) :
    (∃ C : V, V ⊧/![C,p,n,y] universalIterationCertificate.val) ↔ y = qqAlls p n := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨hm,hr,_⟩ := (universalIterationCertificate_eval _ _ _ _).mp hC
    have H (i : V) : ∀ z : V, ⟪i,z⟫ ∈ C → z = qqAlls p i := by
      induction i using ISigma1.pi1_order_induction
      · definability
      case ind i ih =>
        intro z h
        rcases hr i z h with ⟨rfl,rfl⟩ | ⟨j,hj,rfl,u,_,hm,rfl⟩
        · simp
        · rw [qqAlls_succ,ih j hj u hm]
    exact H n y hm
  · rintro rfl
    let R := fun i r : V => r = ⟪i,qqAlls p i⟫
    have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
    obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
      (n+1) (fun _ _ => ⟨_,rfl⟩)
    let P := fun r : V => ∃ i ≤ n, r = ⟪i,qqAlls p i⟫
    have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
    obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨B,by
      rintro r ⟨i,hi,rfl⟩
      obtain ⟨j,hj,h⟩ := hB i (lt_succ_iff_le.mpr hi)
      exact h ▸ hj⟩).exists
    refine ⟨C,(universalIterationCertificate_eval _ _ _ _).mpr
      ⟨(hC _).mpr ⟨n,le_rfl,rfl⟩,?_,?_⟩⟩
    · intro i z h
      obtain ⟨q,hq,he⟩ := (hC _).mp h
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
      rcases zero_or_succ i with rfl | ⟨j,rfl⟩
      · exact Or.inl ⟨rfl,qqAlls_zero _⟩
      · have e : ⟪j,qqAlls p j⟫ ∈ C :=
          (hC _).mpr ⟨j,(lt_add_one j).le.trans hq,rfl⟩
        exact Or.inr ⟨j,lt_add_one _,rfl,_,(le_pair_right _ _).trans_lt (lt_of_mem e),e,qqAlls_succ _ _⟩
    · intro r hr
      obtain ⟨i,_,e⟩ := (hC _).mp hr
      exact ⟨i,qqAlls p i,e⟩

#print axioms universalIterationCertificate_iff
end
end TruthLib.RigidityFullReflection
