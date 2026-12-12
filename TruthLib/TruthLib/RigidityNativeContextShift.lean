import TruthLib.RigidityNativeFreeFormulaShift
import TruthLib.RigidityNativeSingleTermSubst

/-! Exact bounded certificates for free-variable shifts of proof contexts
and for opening a native binder at free variable zero. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def contextShiftCertificate : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “B s t.
    (∀ x < s, x ∈ s → ∃ y < t, y ∈ t ∧
      ∃ C < B, ∃ K < B, !freeShiftFormulaCertificate C K x y) ∧
    (∀ y < t, y ∈ t → ∃ x < s, x ∈ s ∧
      ∃ C < B, ∃ K < B, !freeShiftFormulaCertificate C K x y)”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
attribute [local irreducible] freeShiftFormulaCertificate shiftGraph

noncomputable def contextShiftBoundDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “x B. (!(isUFormula ℒₒᵣ).pi x →
      ∃ y, !(shiftGraph ℒₒᵣ) y x ∧
        ∃ C < B, ∃ K < B, !freeShiftFormulaCertificate C K x y)”

private theorem contextShiftBound_eval (x B : V) :
  (V ⊧/![x,B] contextShiftBoundDef.val) ↔
  (IsUFormula ℒₒᵣ x → ∃ C < B, ∃ K < B,
     V ⊧/![C,K,x,shift ℒₒᵣ x] freeShiftFormulaCertificate.val) := by
  simp [contextShiftBoundDef, Semiformula.Evalb, Matrix.comp_vecCons',
    Matrix.constant_eq_singleton, Function.comp_def]

theorem contextShiftCertificate_iff (s t : V) (hs : ∀ x ∈ s, IsUFormula ℒₒᵣ x) :
    (∃ B : V, V ⊧/![B,s,t] contextShiftCertificate.val) ↔ t = setShift ℒₒᵣ s := by
  constructor
  · rintro ⟨B,h⟩
    simp [contextShiftCertificate, Semiformula.Evalb, Matrix.comp_vecCons',
      Matrix.constant_eq_singleton, Function.comp_def] at h
    apply mem_ext
    intro y
    rw [mem_setShift_iff]
    constructor
    · intro hy
      obtain ⟨x,_,hx,C,_,K,_,hc⟩ := h.2 y (lt_of_mem hy) hy
      exact ⟨x,hx,(freeShiftFormulaCertificate_iff _ _ (hs _ hx)).mp ⟨C,K,hc⟩⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,_,hz,C,_,K,_,hc⟩ := h.1 x (lt_of_mem hx) hx
      exact ((freeShiftFormulaCertificate_iff _ _ (hs _ hx)).mp ⟨C,K,hc⟩) ▸ hz
  · rintro rfl
    let R := fun x B : V => IsUFormula ℒₒᵣ x → ∃ C < B, ∃ K < B,
      V ⊧/![C,K,x,shift ℒₒᵣ x] freeShiftFormulaCertificate.val
    have hR : 𝚺ᴬ₁.DefinableRel R :=
      (show 𝚺ᴬ₁-Relation[V] R via contextShiftBoundDef from .mk fun v => by
        simpa only [R, ← Matrix.fun_eq_vec_two v] using contextShiftBound_eval (v 0) (v 1)).to_definable
    obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR s
      (fun x _ => by
        by_cases hx : IsUFormula ℒₒᵣ x
        · obtain ⟨C,K,h⟩ := freeShiftFormulaCertificate_complete x hx
          exact ⟨max C K + 1,fun _ => ⟨C,(le_max_left ..).trans_lt (lt_add_one _),
            K,(le_max_right ..).trans_lt (lt_add_one _),h⟩⟩
        · exact ⟨0,fun hp => (hx hp).elim⟩)
    have hb (x : V) (hx : x ∈ s) : ∃ C < B, ∃ K < B,
        V ⊧/![C,K,x,shift ℒₒᵣ x] freeShiftFormulaCertificate.val := by
      obtain ⟨D,hD,hh⟩ := hB x (lt_of_mem hx)
      obtain ⟨C,hC,K,hK,h⟩ := hh (hs x hx)
      exact ⟨C,hC.trans hD,K,hK.trans hD,h⟩
    refine ⟨B,?_⟩
    simp [contextShiftCertificate, Semiformula.Evalb, Matrix.comp_vecCons',
      Matrix.constant_eq_singleton, Function.comp_def]
    constructor
    · intro x _ hx
      have hy : shift ℒₒᵣ x ∈ setShift ℒₒᵣ s := mem_setShift_iff.mpr ⟨x,hx,rfl⟩
      exact ⟨_,lt_of_mem hy,hy,hb x hx⟩
    · intro y _ hy
      obtain ⟨x,hx,rfl⟩ := mem_setShift_iff.mp hy
      exact ⟨x,lt_of_mem hx,hx,hb x hx⟩

#print axioms contextShiftCertificate_iff
end
end TruthLib.RigidityFullReflection
