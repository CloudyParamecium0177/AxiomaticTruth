import TruthLib.RigidityNativeScopedTerm

/-! Direct bounded chart for the exact Foundation term binder bound. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def nativeBVMax : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “y a b. (a ≤ b ∧ y = b) ∨ (b ≤ a ∧ y = a)”

def nativeTermBVRow : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C t y.
    (∃ z < t, !qqBvarDef t z ∧ y = z+1) ∨
    (∃ z < t, !qqFvarDef t z ∧ y = 0) ∨
    (∃ f < t, !qqFuncDef t 0 f 0 ∧ y = 0) ∨
    (∃ f < t, ∃ v < t, ∃ a < v, ∃ d < v, ∃ b < d,
      !qqFuncDef t 2 f v ∧ !adjoinDef v a d ∧ !adjoinDef d b 0 ∧
      ∃ x < C, ∃ z < C, :⟪a,x⟫:∈ C ∧ :⟪b,z⟫:∈ C ∧ !nativeBVMax y x z)”

attribute [local irreducible] nativeTermBVRow

def nativeTermBVTable : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “C. ∀ r < C, r ∈ C → ∃ s <⁺ r, ∃ z <⁺ r, !pairDef r s z ∧ !nativeTermBVRow C s z”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem nativeBVMax_eval (y a b : V) : (V ⊧/![y,a,b] nativeBVMax.val) ↔ y = max a b := by
  simp only [nativeBVMax, Semiformula.Evalb]
  cases le_total a b with
  | inl h =>
    rw [max_eq_right h]
    constructor
    · rintro (⟨_,e⟩ | ⟨hab,e⟩)
      · exact e
      · exact e.trans (le_antisymm h hab)
    · exact fun e => Or.inl ⟨h,e⟩
  | inr h =>
    rw [max_eq_left h]
    constructor
    · rintro (⟨hab,e⟩ | ⟨_,e⟩)
      · exact e.trans (le_antisymm h hab)
      · exact e
    · exact fun e => Or.inr ⟨h,e⟩

private theorem nativeTermBVRow_eval (C t y : V) :
    (V ⊧/![C,t,y] nativeTermBVRow.val) ↔
    (∃ z < t, t = ^#z ∧ y = z+1) ∨
    (∃ z < t, t = ^&z ∧ y = 0) ∨
    (∃ f < t, t = ^func 0 f 0 ∧ y = 0) ∨
    (∃ f < t, ∃ v < t, ∃ a < v, ∃ d < v, ∃ b < d,
      t = ^func 2 f v ∧ v = a ∷ d ∧ d = b ∷ 0 ∧
      ∃ x < C, ∃ z < C, ⟪a,x⟫ ∈ C ∧ ⟪b,z⟫ ∈ C ∧ y = max x z) := by
  simp [nativeTermBVRow, Semiformula.Evalb, nativeBVMax_eval]

theorem nativeTermBVTable_eval (C : V) :
    (V ⊧/![C] nativeTermBVTable.val) ↔
      (∀ s z : V, ⟪s,z⟫ ∈ C → V ⊧/![C,s,z] nativeTermBVRow.val) ∧
      (∀ r ∈ C, ∃ s z : V, r = ⟪s,z⟫) := by
  simp [nativeTermBVTable,Semiformula.Evalb]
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

private theorem vec2 (v : V) (hv : IsUTermVec ℒₒᵣ 2 v) :
    ∃ a b : V, v = ?[a,b] ∧ IsUTerm ℒₒᵣ a ∧ IsUTerm ℒₒᵣ b := by
  obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
  refine ⟨a,b,rfl,?_,?_⟩
  · simpa using hv.nth (show (0 : V) < 2 from by simp)
  · simpa using hv.nth (show (1 : V) < 2 from by simp)

theorem nativeBVVecZero : termBVVec ℒₒᵣ (0 : V) 0 = 0 := by
  exact IsUTerm.BV.construction.resultVec_nil ℒₒᵣ ![]

theorem nativeBVVec2 (a b : V) (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b) :
    listMax (termBVVec ℒₒᵣ (2 : V) ?[a,b]) = max (termBV ℒₒᵣ a) (termBV ℒₒᵣ b) := by
  have hb₀ : IsUTermVec ℒₒᵣ (0 : V) 0 := by simp
  have hb₁ : IsUTermVec ℒₒᵣ (1 : V) ?[b] := by simpa using hb
  rw [← one_add_one_eq_two,termBVVec_cons ha hb₁]
  rw [show (1:V)=0+1 by simp,termBVVec_cons hb hb₀]
  simp [nativeBVVecZero]

private theorem func_arity {k f : V} (hf : (ℒₒᵣ).IsFunc k f) : k = 0 ∨ k = 2 := by
  rcases isFunc_iff_LOR.mp hf with (⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩)
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h

theorem nativeTermBVRows_sound (C : V)
    (hC : ∀ t y : V, ⟪t,y⟫ ∈ C → V ⊧/![C,t,y] nativeTermBVRow.val) :
    ∀ t : V, IsUTerm ℒₒᵣ t → ∀ y : V, ⟪t,y⟫ ∈ C → y = termBV ℒₒᵣ t := by
  apply IsUTerm.induction (L := ℒₒᵣ) 𝚷 (P := fun t : V =>
    ∀ y : V, ⟪t,y⟫ ∈ C → y = termBV ℒₒᵣ t) (by definability)
  · intro z y hy
    have h := (nativeTermBVRow_eval _ _ _).mp (hC _ _ hy)
    simp [qqBvar,qqFvar,qqFunc] at h
    simpa using h.2
  · intro z y hy
    have h := (nativeTermBVRow_eval _ _ _).mp (hC _ _ hy)
    simp [qqBvar,qqFvar,qqFunc] at h
    simpa using h.2
  · intro k f v hf hv ih y hy
    rcases func_arity hf with rfl | rfl
    · have hz : v = 0 := len_zero_iff_eq_nil.mp hv.lh.symm
      subst v
      have h := (nativeTermBVRow_eval _ _ _).mp (hC _ _ hy)
      simp [qqBvar,qqFvar,qqFunc] at h
      simpa [termBV_func hf hv, nativeBVVecZero] using h.2
    · obtain ⟨a,b,rfl,ha,hb⟩ := vec2 _ hv
      have h := (nativeTermBVRow_eval _ _ _).mp (hC _ _ hy)
      simp [qqBvar,qqFvar,qqFunc] at h
      obtain ⟨_,_,x,_,z,_,hx,hz,he⟩ := h
      have ia : x = termBV ℒₒᵣ a := by simpa using ih 0 (by simp) x (by simpa using hx)
      have ib : z = termBV ℒₒᵣ b := by simpa using ih 1 (by simp) z (by simpa using hz)
      rwa [termBV_func hf hv,nativeBVVec2 a b ha hb,←ia,←ib]

theorem nativeTermBVTable_complete (t : V) :
    ∃ C : V, (V ⊧/![C] nativeTermBVTable.val) ∧
      (∀ q ≤ t, IsUTerm ℒₒᵣ q → ⟪q,termBV ℒₒᵣ q⟫ ∈ C) := by
  let G := fun q r : V => r = ⟪q,termBV ℒₒᵣ q⟫
  have hG : 𝚺ᴬ₁.DefinableRel G := by unfold G; definability
  obtain ⟨D,hD⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hG
    (t+1) (fun q _ => ⟨_,rfl⟩)
  let P := fun r : V => ∃ q ≤ t, IsUTerm ℒₒᵣ q ∧ r = ⟪q,termBV ℒₒᵣ q⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨D, by
    rintro r ⟨q,hq,_,rfl⟩
    obtain ⟨j,hj,h⟩ := hD q (lt_succ_iff_le.mpr hq)
    exact h ▸ hj⟩).exists
  have enters (q : V) (hq : q ≤ t) (hl : IsUTerm ℒₒᵣ q) : ⟪q,termBV ℒₒᵣ q⟫ ∈ C :=
    (hC _).mpr ⟨q,hq,hl,rfl⟩
  refine ⟨C,(nativeTermBVTable_eval C).mpr ⟨?_,?_⟩,enters⟩
  · intro q z hz
    obtain ⟨q',hq,hl,he⟩ := (hC _).mp hz
    obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
    apply (nativeTermBVRow_eval _ _ _).mpr
    rcases hl.case with ⟨i,rfl⟩ | ⟨x,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · exact Or.inl ⟨i,by simp,rfl,by simp⟩
    · exact Or.inr <| Or.inl ⟨x,by simp,rfl,by simp⟩
    · rcases func_arity hf with rfl | rfl
      · obtain rfl := len_zero_iff_eq_nil.mp hv.lh.symm
        exact Or.inr <| Or.inr <| Or.inl ⟨f,by simp,rfl,by simp [hf, nativeBVVecZero]⟩
      · obtain ⟨a,b,rfl,ha,hb⟩ := vec2 _ hv
        have ha' : a < ^func (2:V) f ?[a,b] := (lt_adjoin a ?[b]).trans (terms_lt_qqFunc _ _ _)
        have hb' : b < ^func (2:V) f ?[a,b] :=
          (lt_adjoin b 0).trans ((lt_adjoin' a ?[b]).trans (terms_lt_qqFunc _ _ _))
        have ea := enters a (ha'.le.trans hq) ha
        have eb := enters b (hb'.le.trans hq) hb
        exact Or.inr <| Or.inr <| Or.inr
          ⟨f,by simp,?[a,b],by simp,a,by simp,?[b],by simp,b,by simp,rfl,rfl,rfl,
           _,(le_pair_right _ _).trans_lt (lt_of_mem ea),
           _,(le_pair_right _ _).trans_lt (lt_of_mem eb),ea,eb,
           (termBV_func hf hv).trans (nativeBVVec2 a b ha hb)⟩
  · intro r hr
    obtain ⟨q,_,_,e⟩ := (hC _).mp hr
    exact ⟨q,termBV ℒₒᵣ q,e⟩

#print axioms nativeTermBVRows_sound
#print axioms nativeTermBVTable_complete
end TruthLib.RigidityFullReflection
