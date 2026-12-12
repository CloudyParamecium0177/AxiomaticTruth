import TruthLib.RigidityNativeUniversalIteration

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def concatRow : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C a v y. (v = 0 ∧ !adjoinDef y a 0) ∨
    ∃ h < v, ∃ t < v, !adjoinDef v h t ∧ ∃ z < C, :⟪t,z⟫:∈ C ∧ !adjoinDef y h z”

def concatCertificate : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C a v y. :⟪v,y⟫:∈ C ∧
    ∀ r < C, r ∈ C → ∃ u <⁺ r, ∃ z <⁺ r, !pairDef r u z ∧ !concatRow C a u z”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem concatCertificate_eval (C a v y : V) :
    (V ⊧/![C,a,v,y] concatCertificate.val) ↔
    ⟪v,y⟫ ∈ C ∧ (∀ u z : V, ⟪u,z⟫ ∈ C → V ⊧/![C,a,u,z] concatRow.val) ∧
      (∀ r ∈ C, ∃ u z : V, r = ⟪u,z⟫) := by
  simp [concatCertificate,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
  intro _
  constructor
  · intro h
    refine ⟨fun u z hi => ?_,fun r hr => ?_⟩
    · obtain ⟨u',_,z',_,e,h⟩ := h _ (lt_of_mem hi) hi
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp e
      exact h
    · obtain ⟨u,_,z,_,e,_⟩ := h r (lt_of_mem hr) hr
      exact ⟨u,z,e⟩
  · rintro ⟨h,e⟩ r _ hr
    obtain ⟨u,z,rfl⟩ := e r hr
    exact ⟨u,by simp,z,by simp,rfl,h u z hr⟩

private theorem concatRows_sound (C a : V)
    (hC : ∀ t z : V, ⟪t,z⟫ ∈ C → V ⊧/![C,a,t,z] concatRow.val) :
    ∀ v y : V, ⟪v,y⟫ ∈ C → y = concat v a := by
  apply adjoin_ISigma1.pi1_succ_induction
    (P := fun v : V => ∀ y : V, ⟪v,y⟫ ∈ C → y = concat v a) (by definability)
  · intro y h
    have e := hC _ _ h
    simpa [concatRow,Semiformula.Evalb] using e
  · intro h t ih y hmem
    have e := hC _ _ hmem
    simp [concatRow,Semiformula.Evalb] at e
    obtain ⟨z,_,eh,rfl⟩ := e
    rw [ih z eh]
    simp

theorem concatCertificate_iff (a v y : V) :
    (∃ C : V, V ⊧/![C,a,v,y] concatCertificate.val) ↔ y = concat v a := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨hm,hr,_⟩ := (concatCertificate_eval _ _ _ _).mp h
    exact concatRows_sound C a hr v y hm
  · rintro rfl
    let R := fun t r : V => r = ⟪t,concat t a⟫
    have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
    obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
      (v+1) (fun _ _ => ⟨_,rfl⟩)
    let P := fun r : V => ∃ t ≤ v, r = ⟪t,concat t a⟫
    have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
    obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨B,by
      rintro r ⟨i,hi,rfl⟩
      obtain ⟨j,hj,h⟩ := hB i (lt_succ_iff_le.mpr hi)
      exact h ▸ hj⟩).exists
    refine ⟨C,(concatCertificate_eval _ _ _ _).mpr ⟨(hC _).mpr ⟨v,le_rfl,rfl⟩,?_,?_⟩⟩
    · intro t z h
      obtain ⟨u,hu,e⟩ := (hC _).mp h
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp e
      rcases nil_or_adjoin t with rfl | ⟨q,r,rfl⟩
      · simp [concatRow,Semiformula.Evalb]
      · have e : ⟪r,concat r a⟫ ∈ C := (hC _).mpr ⟨r,(lt_adjoin' q r).le.trans hu,rfl⟩
        have hh : concat r a < C := (le_pair_right _ _).trans_lt (lt_of_mem e)
        simp [concatRow,Semiformula.Evalb,e,hh]
    · intro r hr
      obtain ⟨t,_,e⟩ := (hC _).mp hr
      exact ⟨t,concat t a,e⟩

#print axioms concatCertificate_iff
end
end TruthLib.RigidityFullReflection
