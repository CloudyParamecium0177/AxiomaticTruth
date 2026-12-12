import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions

/-! Direct bounded certificate for literal native free-variable shift on arithmetic terms. -/
namespace TruthLib.RigidityFullReflection
set_option maxHeartbeats 2000000
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def freeTermShiftRow : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C t y.
    (∃ z < t, !qqBvarDef t z ∧ t = y) ∨
    (∃ z < t, !qqFvarDef t z ∧ !qqFvarDef y (z + 1)) ∨
    (∃ f < t, !qqFuncDef t 0 f 0 ∧ t = y) ∨
    (∃ f < t, ∃ v < t, ∃ a < v, ∃ d < v, ∃ b < d,
      !qqFuncDef t 2 f v ∧ !adjoinDef v a d ∧ !adjoinDef d b 0 ∧
      ∃ x < C, ∃ z < C, :⟪a,x⟫:∈ C ∧ :⟪b,z⟫:∈ C ∧
      ∃ u < y, ∃ e < u, !qqFuncDef y 2 f u ∧ !adjoinDef u x e ∧ !adjoinDef e z 0)”

attribute [local irreducible] freeTermShiftRow
def freeTermShiftCertificate : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C t y. :⟪t,y⟫:∈ C ∧
    ∀ r < C, r ∈ C → ∃ s <⁺ r, ∃ z <⁺ r, !pairDef r s z ∧ !freeTermShiftRow C s z”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem opVec₂ (a b f : V) (hf : (ℒₒᵣ).IsFunc 2 f)
    (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b) :
    termShift ℒₒᵣ (^func 2 f ?[a,b]) = ^func 2 f ?[termShift ℒₒᵣ a,termShift ℒₒᵣ b] := by
  simp [hf,ha,hb]

private theorem opVec₀ (f : V) (hf : (ℒₒᵣ).IsFunc 0 f) :
    termShift ℒₒᵣ (^func 0 f 0) = ^func 0 f 0 := by simp [hf]

theorem freeTermShiftCertificate_eval (C t y : V) :
    (V ⊧/![C,t,y] freeTermShiftCertificate.val) ↔
    ⟪t,y⟫ ∈ C ∧ (∀ s z : V, ⟪s,z⟫ ∈ C → V ⊧/![C,s,z] freeTermShiftRow.val) ∧
      (∀ r ∈ C, ∃ s z : V, r = ⟪s,z⟫) := by
  simp [freeTermShiftCertificate,Semiformula.Evalb]
  intro _
  constructor
  · intro hr
    refine ⟨fun a u hu => ?_,fun i hi => ?_⟩
    · obtain ⟨b,_,v,_,he,hb⟩ := hr _ (lt_of_mem hu) hu
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
      simpa [Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def] using hb
    · obtain ⟨b,_,v,_,he,_⟩ := hr i (lt_of_mem hi) hi
      exact ⟨b,v,he⟩
  · rintro ⟨hr,hm⟩ i _ hi
    obtain ⟨b,v,rfl⟩ := hm i hi
    exact ⟨b,by simp,v,by simp,rfl,by simpa [Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def] using hr b v hi⟩

private theorem freeTermShiftRow_eval (C t y : V) :
    (V ⊧/![C,t,y] freeTermShiftRow.val) ↔
    (∃ z < t, t = ^#z ∧ t = y) ∨
    (∃ z < t, t = ^&z ∧ y = ^&(z+1)) ∨
    (∃ f < t, t = ^func 0 f 0 ∧ t = y) ∨
    (∃ f < t, ∃ v < t, ∃ a < v, ∃ d < v, ∃ b < d,
      t = ^func 2 f v ∧ v = a ∷ d ∧ d = b ∷ 0 ∧
      ∃ x < C, ∃ z < C, ⟪a,x⟫ ∈ C ∧ ⟪b,z⟫ ∈ C ∧
      ∃ u < y, ∃ e < u, y = ^func 2 f u ∧ u = x ∷ e ∧ e = z ∷ 0) := by
  simp [freeTermShiftRow, Semiformula.Evalb]

private theorem vec_two (v : V) (hv : IsUTermVec ℒₒᵣ 2 v) :
    ∃ a b : V, v = ?[a,b] ∧ IsUTerm ℒₒᵣ a ∧ IsUTerm ℒₒᵣ b := by
  obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
  refine ⟨a,b,rfl,?_,?_⟩
  · simpa using hv.nth (show (0 : V) < 2 from by simp)
  · simpa using hv.nth (show (1 : V) < 2 from by simp)

theorem freeTermShiftRows_sound (C : V)
    (hC : ∀ t y : V, ⟪t,y⟫ ∈ C → V ⊧/![C,t,y] freeTermShiftRow.val) :
    ∀ t : V, IsUTerm ℒₒᵣ t → ∀ y : V, ⟪t,y⟫ ∈ C → y = termShift ℒₒᵣ t := by
  apply IsUTerm.induction (L := ℒₒᵣ) 𝚷 (P := fun t : V =>
    ∀ y : V, ⟪t,y⟫ ∈ C → y = termShift ℒₒᵣ t) (by definability)
  · intro z y hy
    have h := (freeTermShiftRow_eval _ _ _).mp (hC _ _ hy)
    simp [qqBvar,qqFvar,qqFunc] at h
    rw [termShift_bvar]
    exact h.2.symm
  · intro z y hy
    have h := (freeTermShiftRow_eval _ _ _).mp (hC _ _ hy)
    simp [qqBvar,qqFvar,qqFunc] at h
    rw [termShift_fvar]
    exact h.2
  · intro k f v hf hv ih y hy
    have hk : k = 0 ∨ k = 2 := by
      rcases isFunc_iff_LOR.mp hf with (⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr h
    rcases hk with rfl | rfl
    · have hz : v = 0 := len_zero_iff_eq_nil.mp hv.lh.symm
      subst v
      have h := (freeTermShiftRow_eval _ _ _).mp (hC _ _ hy)
      rw [opVec₀ _ hf]
      simp [qqBvar,qqFvar,qqFunc] at h
      exact h.2.symm
    · obtain ⟨a,b,rfl,ha,hb⟩ := vec_two _ hv
      have h := (freeTermShiftRow_eval _ _ _).mp (hC _ _ hy)
      simp [qqBvar,qqFvar,qqFunc] at h
      obtain ⟨_,_,x,_,z,_,hx,hz,_,he⟩ := h
      have ia : x = termShift ℒₒᵣ a := by simpa using ih 0 (by simp) x (by simpa using hx)
      have ib : z = termShift ℒₒᵣ b := by simpa using ih 1 (by simp) z (by simpa using hz)
      rw [opVec₂ _ _ _ hf ha hb,he,ia,ib]
      rfl


theorem freeTermShiftChart_complete (t : V) :
    ∃ C : V,
      (∀ q ≤ t, IsUTerm ℒₒᵣ q → ⟪q,termShift ℒₒᵣ q⟫ ∈ C) ∧
      (∀ q z : V, ⟪q,z⟫ ∈ C → V ⊧/![C,q,z] freeTermShiftRow.val) ∧
      (∀ r ∈ C, ∃ q z : V, r = ⟪q,z⟫) := by
  let G := fun q r : V => r = ⟪q,termShift ℒₒᵣ q⟫
  have hG : 𝚺ᴬ₁.DefinableRel G := by unfold G; definability
  obtain ⟨D,hD⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hG
    (t+1) (fun q _ => ⟨_,rfl⟩)
  let P := fun r : V => ∃ q ≤ t, IsUTerm ℒₒᵣ q ∧ r = ⟪q,termShift ℒₒᵣ q⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨D, by
    rintro r ⟨q,hq,_,rfl⟩
    obtain ⟨j,hj,h⟩ := hD q (lt_succ_iff_le.mpr hq)
    exact h ▸ hj⟩).exists
  have enters (q : V) (hq : q ≤ t) (hl : IsUTerm ℒₒᵣ q) : ⟪q,termShift ℒₒᵣ q⟫ ∈ C :=
    (hC _).mpr ⟨q,hq,hl,rfl⟩
  refine ⟨C,enters,?_,?_⟩
  · intro q z hz
    obtain ⟨q',hq,hl,he⟩ := (hC _).mp hz
    obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
    apply (freeTermShiftRow_eval _ _ _).mpr
    rcases hl.case with ⟨i,rfl⟩ | ⟨x,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · exact Or.inl ⟨i,by simp,rfl,by simp⟩
    · exact Or.inr <| Or.inl ⟨x,by simp,rfl,by simp⟩
    · have hk : k = 0 ∨ k = 2 := by
        rcases isFunc_iff_LOR.mp hf with (⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩)
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inr h
      rcases hk with rfl | rfl
      · obtain rfl := len_zero_iff_eq_nil.mp hv.lh.symm
        exact Or.inr <| Or.inr <| Or.inl ⟨f,by simp,rfl,(opVec₀ _ hf).symm⟩
      · obtain ⟨a,b,rfl,ha,hb⟩ := vec_two _ hv
        have ha' : a < ^func (2:V) f ?[a,b] := (lt_adjoin a ?[b]).trans (terms_lt_qqFunc _ _ _)
        have hb' : b < ^func (2:V) f ?[a,b] :=
          (lt_adjoin b 0).trans ((lt_adjoin' a ?[b]).trans (terms_lt_qqFunc _ _ _))
        have ea := enters a (ha'.le.trans hq) ha
        have eb := enters b (hb'.le.trans hq) hb
        rw [opVec₂ _ _ _ hf ha hb]
        exact Or.inr <| Or.inr <| Or.inr
          ⟨f,by simp,?[a,b],by simp,a,by simp,?[b],by simp,b,by simp,rfl,rfl,rfl,
           termShift ℒₒᵣ a,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ea),
           termShift ℒₒᵣ b,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem eb),ea,eb,
           ?[termShift ℒₒᵣ a,termShift ℒₒᵣ b],by simp,?[termShift ℒₒᵣ b],by simp,rfl,rfl,rfl⟩
  · intro r hr
    obtain ⟨q,_,_,e⟩ := (hC _).mp hr
    exact ⟨q,termShift ℒₒᵣ q,e⟩

theorem freeTermShiftCertificate_complete (t : V) (ht : IsUTerm ℒₒᵣ t) :
    ∃ C : V, V ⊧/![C,t,termShift ℒₒᵣ t] freeTermShiftCertificate.val := by
  obtain ⟨C,hMem,hRows,hShape⟩ := freeTermShiftChart_complete t
  exact ⟨C,(freeTermShiftCertificate_eval _ _ _).mpr ⟨hMem t le_rfl ht,hRows,hShape⟩⟩

theorem freeTermShiftCertificate_iff (t y : V) (ht : IsUTerm ℒₒᵣ t) :
    (∃ C : V, V ⊧/![C,t,y] freeTermShiftCertificate.val) ↔ y = termShift ℒₒᵣ t := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨hroot,hrows,_⟩ := (freeTermShiftCertificate_eval _ _ _).mp h
    exact freeTermShiftRows_sound C hrows t ht y hroot
  · rintro rfl
    exact freeTermShiftCertificate_complete t ht

#print axioms freeTermShiftCertificate_iff
end TruthLib.RigidityFullReflection
