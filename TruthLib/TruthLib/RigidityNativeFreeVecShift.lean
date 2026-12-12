import TruthLib.RigidityTermVectorCertificate
import TruthLib.RigidityNativeFreeTermShift

/-! Literal bounded free-variable shift of a native arithmetic term vector. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 1600000


-- The head chart is checked once (not rebuilt at every vector entry).
def freeShiftChartReady : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “C. ∀ r < C, r ∈ C →
    ∃ s <⁺ r, ∃ z <⁺ r, !pairDef r s z ∧ !freeTermShiftRow C s z”

def freeShiftVecCertificate : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C H v y. !freeShiftChartReady C ∧ :⟪v,y⟫:∈ H ∧
    ∀ r < H, r ∈ H → ∃ s <⁺ r, ∃ z <⁺ r, !pairDef r s z ∧ !vectorRow C H s z”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def freeShiftVec (v : V) : V := termShiftVec ℒₒᵣ (len v) v

private theorem freeShiftVec_definable : 𝚺ᴬ₁-Function₁ (freeShiftVec : V → V) := by
  unfold freeShiftVec
  definability

@[simp] private theorem freeShiftVec_zero : freeShiftVec (0 : V) = 0 := by
  simp [freeShiftVec]

private theorem freeShiftVec_cons (a u : V) (ha : IsUTerm ℒₒᵣ a)
    (hu : IsUTermVec ℒₒᵣ (len u) u) :
    freeShiftVec (a ∷ u) = termShift ℒₒᵣ a ∷ freeShiftVec u := by
  simp [freeShiftVec,termShiftVec_cons ha hu]

private theorem vecLeg_cons (a u : V) (h : IsUTermVec ℒₒᵣ (len (a ∷ u)) (a ∷ u)) :
    IsUTerm ℒₒᵣ a ∧ IsUTermVec ℒₒᵣ (len u) u := by
  exact ⟨by simpa using h.nth (i := 0) (by simp),
    ⟨rfl,fun i hi => by simpa using h.nth (i := i+1) (by simpa using hi)⟩⟩

private theorem readPairTable (C : V) (F : V → V → Prop) :
    (∀ r < C, r ∈ C → ∃ s ≤ r, ∃ z ≤ r, r = ⟪s,z⟫ ∧ F s z) ↔
      (∀ s z : V, ⟪s,z⟫ ∈ C → F s z) ∧ (∀ r ∈ C, ∃ s z : V, r = ⟪s,z⟫) := by
  constructor
  · intro h
    refine ⟨fun s z hz => ?_,fun r hr => ?_⟩
    · obtain ⟨a,_,b,_,he,hf⟩ := h _ (lt_of_mem hz) hz
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
      exact hf
    · obtain ⟨a,_,b,_,he,_⟩ := h _ (lt_of_mem hr) hr
      exact ⟨a,b,he⟩
  · rintro ⟨h,h'⟩ r _ hr
    obtain ⟨a,b,rfl⟩ := h' _ hr
    exact ⟨a,by simp,b,by simp,rfl,h _ _ hr⟩

theorem freeShiftVecCertificate_eval (C H v y : V) :
    (V ⊧/![C,H,v,y] freeShiftVecCertificate.val) ↔
      ((∀ s z : V, ⟪s,z⟫ ∈ C → V ⊧/![C,s,z] freeTermShiftRow.val) ∧
        (∀ r ∈ C, ∃ s z : V, r = ⟪s,z⟫)) ∧
      ⟪v,y⟫ ∈ H ∧
      ((∀ s z : V, ⟪s,z⟫ ∈ H → V ⊧/![C,H,s,z] vectorRow.val) ∧
        (∀ r ∈ H, ∃ s z : V, r = ⟪s,z⟫)) := by
  simp [freeShiftVecCertificate,freeShiftChartReady,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def,readPairTable]

private theorem vectorRow_eval (C H v y : V) :
    (V ⊧/![C,H,v,y] vectorRow.val) ↔ (v = 0 ∧ y = 0) ∨
      ∃ a < v, ∃ u < v, ∃ b < y, ∃ z < y,
        v = a ∷ u ∧ y = b ∷ z ∧ ⟪a,b⟫ ∈ C ∧ ⟪u,z⟫ ∈ H := by
  simp [vectorRow,Semiformula.Evalb]

theorem freeShiftVecRows_sound (C H : V)
    (hT : ∀ s z : V, ⟪s,z⟫ ∈ C → V ⊧/![C,s,z] freeTermShiftRow.val)
    (hV : ∀ s z : V, ⟪s,z⟫ ∈ H → V ⊧/![C,H,s,z] vectorRow.val) :
    ∀ v : V, IsUTermVec ℒₒᵣ (len v) v → ∀ y : V, ⟪v,y⟫ ∈ H → y = freeShiftVec v := by
  let := freeShiftVec_definable (V := V)
  apply adjoin_ISigma1.pi1_succ_induction (P := fun v : V =>
    IsUTermVec ℒₒᵣ (len v) v → ∀ y : V, ⟪v,y⟫ ∈ H → y = freeShiftVec v) (by definability)
  · intro _ y hy
    simpa using (vectorRow_eval _ _ _ _).mp (hV _ _ hy)
  · intro a u ih hwv y hy
    obtain ⟨ha,hu⟩ := vecLeg_cons a u hwv
    have h := (vectorRow_eval _ _ _ _).mp (hV _ _ hy)
    simp at h
    obtain ⟨b,_,z,_,rfl,hb,hz⟩ := h
    rw [freeShiftVec_cons _ _ ha hu, freeTermShiftRows_sound _ hT _ ha _ hb,ih hu _ hz]

theorem freeShiftVecCertificate_complete (v : V) (hv : IsUTermVec ℒₒᵣ (len v) v) :
    ∃ C H : V, V ⊧/![C,H,v,freeShiftVec v] freeShiftVecCertificate.val := by
  let := freeShiftVec_definable (V := V)
  obtain ⟨C,hCoverage,hT,hShape⟩ := freeTermShiftChart_complete v
  let R := fun u r : V => r = ⟪u,freeShiftVec u⟫
  have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
  obtain ⟨D,hD⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
    (v+1) (fun _ _ => ⟨_,rfl⟩)
  let P := fun r : V => ∃ u ≤ v, IsUTermVec ℒₒᵣ (len u) u ∧ r = ⟪u,freeShiftVec u⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨H,hH⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨D,by
    rintro r ⟨u,hu,_,rfl⟩
    obtain ⟨z,hz,e⟩ := hD u (lt_succ_iff_le.mpr hu)
    exact e ▸ hz⟩).exists
  have enters (u : V) (h : u ≤ v) (hu : IsUTermVec ℒₒᵣ (len u) u) :
      ⟪u,freeShiftVec u⟫ ∈ H := (hH _).mpr ⟨u,h,hu,rfl⟩
  refine ⟨C,H,(freeShiftVecCertificate_eval _ _ _ _).mpr
    ⟨⟨hT,hShape⟩,enters _ le_rfl hv,?_,?_⟩⟩
  · intro u y h
    obtain ⟨u',hu,hl,e⟩ := (hH _).mp h
    obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp e
    apply (vectorRow_eval _ _ _ _).mpr
    rcases nil_or_adjoin u with rfl | ⟨a,b,rfl⟩
    · simp
    · obtain ⟨ha,hb⟩ := vecLeg_cons a b hl
      rw [freeShiftVec_cons _ _ ha hb]
      exact Or.inr ⟨a,by simp,b,by simp,_,by simp,_,by simp,rfl,rfl,
        hCoverage a ((lt_adjoin a b).le.trans hu) ha,
        enters b ((lt_adjoin' a b).le.trans hu) hb⟩
  · intro r hr
    obtain ⟨u,_,_,e⟩ := (hH _).mp hr
    exact ⟨u,freeShiftVec u,e⟩

theorem freeShiftVecCertificate_iff (v y : V) (hv : IsUTermVec ℒₒᵣ (len v) v) :
    (∃ C H : V, V ⊧/![C,H,v,y] freeShiftVecCertificate.val) ↔ y = freeShiftVec v := by
  constructor
  · rintro ⟨C,H,h⟩
    obtain ⟨⟨ht,_⟩,hp,hr,_⟩ := (freeShiftVecCertificate_eval _ _ _ _).mp h
    exact freeShiftVecRows_sound _ _ ht hr _ hv _ hp
  · rintro rfl
    exact freeShiftVecCertificate_complete v hv


#print axioms freeShiftVecCertificate_iff
end TruthLib.RigidityFullReflection
