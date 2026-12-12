
import TruthLib.RigidityFormulaSubstitutionSound
import TruthLib.RigidityNativeSubstLegalWindow
import TruthLib.RigidityNativeSubstWitnessBounds

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
attribute [local irreducible] vectorCertificate binderLiftCertificate

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem rawAtomBounds (tag k R v : V) :
    k < ⟪tag,k,R,v⟫+1 ∧ R < ⟪tag,k,R,v⟫+1 ∧ v < ⟪tag,k,R,v⟫+1 := by
  have h₁ := le_pair_right tag (⟪k,R,v⟫ : V)
  have h₂ := le_pair_right k (⟪R,v⟫ : V)
  exact ⟨(le_pair_left k _).trans_lt (h₁.trans_lt (lt_add_one _)),
    (le_pair_left R v).trans_lt (h₂.trans_lt (h₁.trans_lt (lt_add_one _))),
    (le_pair_right R v).trans_lt (h₂.trans_lt (h₁.trans_lt (lt_add_one _)))⟩

private theorem rowValueBound {C w p y : V} (h : ⟪w,p,y⟫ ∈ C) : y < C :=
  ((le_pair_right p y).trans (le_pair_right _ _)).trans_lt (lt_of_mem h)

private theorem nativeSubstRow_of_Phi (C B w p y : V) (hpC : p < C)
    (hb : BinderBound w B) (ht : ∀ v < C, TermBound w v B)
    (hr : (nativeSubstConstruction (V := V)).Phi ℒₒᵣ {j : V | j ∈ C} ⟪w,p,y⟫) :
    V ⊧/![C,B,w,p,y] substRow.val := by
  obtain ⟨a,b,c,e,ha,H⟩ := hr
  obtain ⟨ea,e⟩ := pair_ext_iff.mp e
  obtain ⟨eb,ec⟩ := pair_ext_iff.mp e
  subst a
  subst b
  subst c
  simp [substRow, substRowAtom, substRowConstant, substRowBinary, substRowBinder,
    Semiformula.Evalb, or_assoc, Matrix.comp_vecCons', Matrix.constant_eq_singleton,
    Function.comp_def, Matrix.empty_eq]
  rcases H with (h | h | h | h | h | h | h | h)
  · obtain ⟨k,R,v,rfl,rfl⟩ := h
    have hv : IsUTermVec ℒₒᵣ k v := (by simpa using ha :
      (ℒₒᵣ).IsRel k R ∧ IsUTermVec ℒₒᵣ k v).2
    obtain ⟨hk,hR,hv'⟩ := rawAtomBounds 0 k R v
    obtain ⟨A,hA,K,hK,H,hH,hu,he⟩ := ht v (hv'.trans hpC) (by rw [←hv.lh]; exact hv)
    rw [← hv.lh] at hu he
    exact Or.inl ⟨k,hk,R,hR,v,hv',_,hu,A,hA,K,hK,H,hH,rfl,he,rfl⟩
  · obtain ⟨k,R,v,rfl,rfl⟩ := h
    have hv : IsUTermVec ℒₒᵣ k v := (by simpa using ha :
      (ℒₒᵣ).IsRel k R ∧ IsUTermVec ℒₒᵣ k v).2
    obtain ⟨hk,hR,hv'⟩ := rawAtomBounds 1 k R v
    obtain ⟨A,hA,K,hK,H,hH,hu,he⟩ := ht v (hv'.trans hpC) (by rw [←hv.lh]; exact hv)
    rw [← hv.lh] at hu he
    exact Or.inr <| Or.inl ⟨k,hk,R,hR,v,hv',_,hu,A,hA,K,hK,H,hH,rfl,he,rfl⟩
  · exact Or.inr <| Or.inr <| Or.inl h
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl h
  · obtain ⟨l,r,u,v,hl,hr,rfl,rfl⟩ := h
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨l,by simp,r,by simp,u,rowValueBound hl,v,rowValueBound hr,rfl,hl,hr,rfl⟩
  · obtain ⟨l,r,u,v,hl,hr,rfl,rfl⟩ := h
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨l,by simp,r,by simp,u,rowValueBound hl,v,rowValueBound hr,rfl,hl,hr,rfl⟩
  · obtain ⟨l,s,⟨hs,hS⟩,rfl,rfl⟩ := h
    have hw₀ := hS 0 (by simp [nativeSubstConstruction, Substs.construction])
    obtain ⟨hz,A,hA,K,hK,H,hH,e⟩ := hb
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl 
      ⟨l,by simp,_,rowValueBound hw₀,_,hz,A,hA,K,hK,H,hH,rfl,e,hw₀,rfl⟩
  · obtain ⟨l,s,⟨hs,hS⟩,rfl,rfl⟩ := h
    have hw₀ := hS 0 (by simp [nativeSubstConstruction, Substs.construction])
    obtain ⟨hz,A,hA,K,hK,H,hH,e⟩ := hb
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| 
      ⟨l,by simp,_,rowValueBound hw₀,_,hz,A,hA,K,hK,H,hH,rfl,e,hw₀,rfl⟩

theorem substCertificate_complete (w p : V) (hw : IsUTermVec ℒₒᵣ (len w) w)
    (hp : IsUFormula ℒₒᵣ p) :
    ∃ C B : V, V ⊧/![C,B,w,p,subst ℒₒᵣ w p] substCertificate.val := by
  obtain ⟨C,hm,hr,hd⟩ := nativeSubstLegalWindow w p hp hw
  obtain ⟨B,hB⟩ := nativeSubstUniformBounds C
  refine ⟨C,B,(substCertificate_eval _ _ _ _ _).mpr ⟨hm,?_,?_⟩⟩
  · intro a q y ha
    obtain ⟨a',q',y',e,hw'⟩ := hd _ ha
    obtain ⟨ea,e⟩ := pair_ext_iff.mp e
    obtain ⟨eq,ey⟩ := pair_ext_iff.mp e
    subst a'
    subst q'
    subst y'
    have hC := lt_of_mem ha
    have haC : a < C := (le_pair_left _ _).trans_lt hC
    have hqC : q < C := ((le_pair_left q y).trans (le_pair_right _ _)).trans_lt hC
    obtain ⟨hb,ht⟩ := hB a haC hw'
    exact nativeSubstRow_of_Phi _ _ _ _ _ hqC hb ht (hr _ ha)
  · intro i hi
    obtain ⟨a,b,c,e,_⟩ := hd i hi
    exact ⟨a,b,c,e⟩

theorem substCertificate_iff (w p y : V) (hw : IsUTermVec ℒₒᵣ (len w) w)
    (hp : IsUFormula ℒₒᵣ p) :
    (∃ C B : V, V ⊧/![C,B,w,p,y] substCertificate.val) ↔ y = subst ℒₒᵣ w p := by
  constructor
  · rintro ⟨C,B,h⟩
    exact substCertificate_sound C B w p y hp hw h
  · rintro rfl
    exact substCertificate_complete w p hw hp

#print axioms substCertificate_complete
#print axioms substCertificate_iff
end
end TruthLib.RigidityFullReflection
