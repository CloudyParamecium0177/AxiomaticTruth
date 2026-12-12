import TruthLib.RigidityVectorLookupCertificate
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Functions

/-! One direct term chart for the two primitive edges needed by native
formula substitution, ordinary term substitution and bound-variable shift.
Function applications use the literal native vectors of arities zero and two. -/
namespace TruthLib.RigidityFullReflection
set_option maxHeartbeats 2000000
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] lookupCertificate
def termOpRow : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “C K m w t y.
    (∃ z < t, !qqBvarDef t z ∧
      ((m = 0 ∧ ∃ B < K, !lookupCertificate B w z y) ∨ (m ≠ 0 ∧ !qqBvarDef y (z + 1)))) ∨
    (∃ z < t, !qqFvarDef t z ∧ t = y) ∨
    (∃ f < t, !qqFuncDef t 0 f 0 ∧ t = y) ∨
    (∃ f < t, ∃ v < t, ∃ a < v, ∃ d < v, ∃ b < d,
      !qqFuncDef t 2 f v ∧ !adjoinDef v a d ∧ !adjoinDef d b 0 ∧
      ∃ x < C, ∃ z < C, :⟪a,x⟫:∈ C ∧ :⟪b,z⟫:∈ C ∧
      ∃ u < y, ∃ e < u, !qqFuncDef y 2 f u ∧ !adjoinDef u x e ∧ !adjoinDef e z 0)”

attribute [local irreducible] termOpRow
def termOpCertificate : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “C K m w t y. :⟪t,y⟫:∈ C ∧
    ∀ r < C, r ∈ C → ∃ s <⁺ r, ∃ z <⁺ r, !pairDef r s z ∧ !termOpRow C K m w s z”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def termOp (m w t : V) : V := by
  classical
  exact if m = 0 then termSubst ℒₒᵣ w t else termBShift ℒₒᵣ t

private theorem termOp_definable (m w : V) : 𝚺ᴬ₁-Function₁ (termOp m w : V → V) := by
  by_cases h : m = 0
  · have e : (termOp m w : V → V) = termSubst ℒₒᵣ w := by
      funext t
      simp [termOp,h]
    rw [e]
    definability
  · have e : (termOp m w : V → V) = termBShift ℒₒᵣ := by
      funext t
      simp [termOp,h]
    rw [e]
    definability

private theorem opVec₂ (m w a b f : V) (hf : (ℒₒᵣ).IsFunc 2 f)
    (ha : IsUTerm ℒₒᵣ a) (hb : IsUTerm ℒₒᵣ b) :
    termOp m w (^func 2 f ?[a,b]) = ^func 2 f ?[termOp m w a,termOp m w b] := by
  by_cases h : m = 0
  · simp [termOp,h,hf,ha,hb]
  · simp [termOp,h,hf,ha,hb]

private theorem opVec₀ (m w f : V) (hf : (ℒₒᵣ).IsFunc 0 f) :
    termOp m w (^func 0 f 0) = ^func 0 f 0 := by
  by_cases h : m = 0 <;> simp [termOp,h,hf]

theorem termOpCertificate_eval (C K m w t y : V) :
    (V ⊧/![C,K,m,w,t,y] termOpCertificate.val) ↔
    ⟪t,y⟫ ∈ C ∧ (∀ s z : V, ⟪s,z⟫ ∈ C → V ⊧/![C,K,m,w,s,z] termOpRow.val) ∧
      (∀ r ∈ C, ∃ s z : V, r = ⟪s,z⟫) := by
  simp [termOpCertificate,Semiformula.Evalb]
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

private theorem termOpRow_eval (C K m w t y : V) :
    (V ⊧/![C,K,m,w,t,y] termOpRow.val) ↔
    (∃ z < t, t = ^#z ∧
      ((m = 0 ∧ ∃ B < K, V ⊧/![B,w,z,y] lookupCertificate.val) ∨ (m ≠ 0 ∧ y = ^#(z+1)))) ∨
    (∃ z < t, t = ^&z ∧ t = y) ∨
    (∃ f < t, t = ^func 0 f 0 ∧ t = y) ∨
    (∃ f < t, ∃ v < t, ∃ a < v, ∃ d < v, ∃ b < d,
      t = ^func 2 f v ∧ v = a ∷ d ∧ d = b ∷ 0 ∧
      ∃ x < C, ∃ z < C, ⟪a,x⟫ ∈ C ∧ ⟪b,z⟫ ∈ C ∧
      ∃ u < y, ∃ e < u, y = ^func 2 f u ∧ u = x ∷ e ∧ e = z ∷ 0) := by
  simp [termOpRow, Semiformula.Evalb]

private theorem vec_two (v : V) (hv : IsUTermVec ℒₒᵣ 2 v) :
    ∃ a b : V, v = ?[a,b] ∧ IsUTerm ℒₒᵣ a ∧ IsUTerm ℒₒᵣ b := by
  obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
  refine ⟨a,b,rfl,?_,?_⟩
  · simpa using hv.nth (show (0 : V) < 2 from by simp)
  · simpa using hv.nth (show (1 : V) < 2 from by simp)

theorem termOpRows_sound (C K m w : V)
    (hC : ∀ t y : V, ⟪t,y⟫ ∈ C → V ⊧/![C,K,m,w,t,y] termOpRow.val) :
    ∀ t : V, IsUTerm ℒₒᵣ t → ∀ y : V, ⟪t,y⟫ ∈ C → y = termOp m w t := by
  let := termOp_definable m w
  apply IsUTerm.induction (L := ℒₒᵣ) 𝚷 (P := fun t : V =>
    ∀ y : V, ⟪t,y⟫ ∈ C → y = termOp m w t) (by definability)
  · intro z y hy
    have h := (termOpRow_eval _ _ _ _ _ _).mp (hC _ _ hy)
    simp [qqBvar,qqFvar,qqFunc] at h
    rcases h.2 with ⟨hm,B,_,hB⟩ | ⟨hm,e⟩
    · have he := (lookupCertificate_iff w z y).mp ⟨B,hB⟩
      simpa [termOp,hm] using he
    · have he : y = ^#(z+1) := e
      simpa [termOp,hm] using he
  · intro z y hy
    have h := (termOpRow_eval _ _ _ _ _ _).mp (hC _ _ hy)
    simp [qqBvar,qqFvar,qqFunc] at h
    have e : y = ^&z := h.2.symm
    by_cases hm : m = 0 <;> simpa [termOp,hm] using e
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
      have h := (termOpRow_eval _ _ _ _ _ _).mp (hC _ _ hy)
      rw [opVec₀ _ _ _ hf]
      simp [qqBvar,qqFvar,qqFunc] at h
      exact h.2.symm
    · obtain ⟨a,b,rfl,ha,hb⟩ := vec_two _ hv
      have h := (termOpRow_eval _ _ _ _ _ _).mp (hC _ _ hy)
      simp [qqBvar,qqFvar,qqFunc] at h
      obtain ⟨_,_,x,_,z,_,hx,hz,_,he⟩ := h
      have ia : x = termOp m w a := by simpa using ih 0 (by simp) x (by simpa using hx)
      have ib : z = termOp m w b := by simpa using ih 1 (by simp) z (by simpa using hz)
      rw [opVec₂ _ _ _ _ _ hf ha hb,he,ia,ib]
      rfl


/-- Collection gathers bounding witnesses for both the output chart and
the literal HFS lookup certificates, over an internal finite interval. -/
theorem termOpChart_complete (m w t : V) :
    ∃ C K : V,
      (∀ q ≤ t, IsUTerm ℒₒᵣ q → ⟪q,termOp m w q⟫ ∈ C) ∧
      (∀ q z : V, ⟪q,z⟫ ∈ C → V ⊧/![C,K,m,w,q,z] termOpRow.val) ∧
      (∀ r ∈ C, ∃ q z : V, r = ⟪q,z⟫) := by
  let := termOp_definable m w
  let R := fun z B : V => V ⊧/![B,w,z,w.[z]] lookupCertificate.val
  have hR : 𝚺ᴬ₁.DefinableRel R := by
    let hD : 𝚺ᴬ₀-Relation₄[V] (fun B w z y => V ⊧/![B,w,z,y] lookupCertificate.val) via
        lookupCertificate := .mk fun v => by
      have hv := Matrix.fun_eq_vec_four v
      change (V ⊧/v lookupCertificate.val) ↔ V ⊧/![v 0,v 1,v 2,v 3] lookupCertificate.val
      rw [← hv]
    have hd : 𝚺ᴬ₁.DefinableRel₄ (fun B w z y : V => V ⊧/![B,w,z,y] lookupCertificate.val) :=
      hD.to_definable.of_zero
    exact Bounding.HierarchySymbol.DefinableRel₄.comp hd
      (Bounding.HierarchySymbol.DefinableFunction.var 1)
      (Bounding.HierarchySymbol.DefinableFunction.const w)
      (Bounding.HierarchySymbol.DefinableFunction.var 0)
      (Bounding.HierarchySymbol.DefinableFunction₂.comp (F := nth (V := V))
        (Bounding.HierarchySymbol.DefinableFunction.const w)
        (Bounding.HierarchySymbol.DefinableFunction.var 0))
  obtain ⟨K,hK⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺)
    hR (t+1) (fun z _ => lookupCertificate_complete w z)
  let G := fun q r : V => r = ⟪q,termOp m w q⟫
  have hG : 𝚺ᴬ₁.DefinableRel G := by unfold G; definability
  obtain ⟨D,hD⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hG
    (t+1) (fun q _ => ⟨_,rfl⟩)
  let P := fun r : V => ∃ q ≤ t, IsUTerm ℒₒᵣ q ∧ r = ⟪q,termOp m w q⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨D, by
    rintro r ⟨q,hq,_,rfl⟩
    obtain ⟨j,hj,h⟩ := hD q (lt_succ_iff_le.mpr hq)
    exact h ▸ hj⟩).exists
  have enters (q : V) (hq : q ≤ t) (hl : IsUTerm ℒₒᵣ q) : ⟪q,termOp m w q⟫ ∈ C :=
    (hC _).mpr ⟨q,hq,hl,rfl⟩
  refine ⟨C,K,enters,?_,?_⟩
  · intro q z hz
    obtain ⟨q',hq,hl,he⟩ := (hC _).mp hz
    obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
    apply (termOpRow_eval _ _ _ _ _ _).mpr
    rcases hl.case with ⟨i,rfl⟩ | ⟨x,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · refine Or.inl ⟨i,by simp,rfl,?_⟩
      by_cases hm : m = 0
      · refine Or.inl ⟨hm,?_⟩
        obtain ⟨B,hB,he⟩ := hK i (lt_succ_iff_le.mpr ((var_lt_qqBvar i).le.trans hq))
        exact ⟨B,hB,by simpa [termOp,hm] using he⟩
      · exact Or.inr ⟨hm,by simp [termOp,hm]⟩
    · exact Or.inr <| Or.inl ⟨x,by simp,rfl,by
        by_cases hm : m = 0 <;> simp [termOp,hm]⟩
    · have hk : k = 0 ∨ k = 2 := by
        rcases isFunc_iff_LOR.mp hf with (⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩)
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inr h
      rcases hk with rfl | rfl
      · obtain rfl := len_zero_iff_eq_nil.mp hv.lh.symm
        exact Or.inr <| Or.inr <| Or.inl ⟨f,by simp,rfl,(opVec₀ _ _ _ hf).symm⟩
      · obtain ⟨a,b,rfl,ha,hb⟩ := vec_two _ hv
        have ha' : a < ^func (2:V) f ?[a,b] := (lt_adjoin a ?[b]).trans (terms_lt_qqFunc _ _ _)
        have hb' : b < ^func (2:V) f ?[a,b] :=
          (lt_adjoin b 0).trans ((lt_adjoin' a ?[b]).trans (terms_lt_qqFunc _ _ _))
        have ea := enters a (ha'.le.trans hq) ha
        have eb := enters b (hb'.le.trans hq) hb
        rw [opVec₂ _ _ _ _ _ hf ha hb]
        exact Or.inr <| Or.inr <| Or.inr
          ⟨f,by simp,?[a,b],by simp,a,by simp,?[b],by simp,b,by simp,rfl,rfl,rfl,
           termOp m w a,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem ea),
           termOp m w b,lt_of_le_of_lt (le_pair_right _ _) (lt_of_mem eb),ea,eb,
           ?[termOp m w a,termOp m w b],by simp,?[termOp m w b],by simp,rfl,rfl,rfl⟩
  · intro r hr
    obtain ⟨q,_,_,e⟩ := (hC _).mp hr
    exact ⟨q,termOp m w q,e⟩

theorem termOpCertificate_complete (m w t : V) (ht : IsUTerm ℒₒᵣ t) :
    ∃ C K : V, V ⊧/![C,K,m,w,t,termOp m w t] termOpCertificate.val := by
  obtain ⟨C,K,hMem,hRows,hShape⟩ := termOpChart_complete m w t
  exact ⟨C,K,(termOpCertificate_eval _ _ _ _ _ _).mpr ⟨hMem t le_rfl ht,hRows,hShape⟩⟩

theorem termOpCertificate_iff (m w t y : V) (ht : IsUTerm ℒₒᵣ t) :
    (∃ C K : V, V ⊧/![C,K,m,w,t,y] termOpCertificate.val) ↔ y = termOp m w t := by
  constructor
  · rintro ⟨C,K,h⟩
    obtain ⟨hroot,hrows,_⟩ := (termOpCertificate_eval _ _ _ _ _ _).mp h
    exact termOpRows_sound C K m w hrows t ht y hroot
  · rintro rfl
    exact termOpCertificate_complete m w t ht

end TruthLib.RigidityFullReflection
