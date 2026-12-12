import TruthLib.RigidityTermVectorCertificate
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
import Foundation.FirstOrder.Arithmetic.HFS.PRF

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] vectorCertificate binderLiftCertificate
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false


section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
noncomputable def substTermBoundDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z v B. ∃ n, !lenDef n v ∧ (!(isUTermVec ℒₒᵣ).pi n v →
    ∃ u < B, !(termSubstVecGraph ℒₒᵣ) u n z v ∧
    ∃ A < B, ∃ K < B, ∃ H < B, ∃ m <⁺ 0, m = 0 ∧ !vectorCertificate A K H m z v u)”

noncomputable def substBinderBoundDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “z B. ∃ u < B, !(qVecGraph ℒₒᵣ) u z ∧
    ∃ A < B, ∃ K < B, ∃ H < B, !binderLiftCertificate A K H z u”

attribute [local irreducible] termSubstVecGraph isUTermVec qVecGraph

theorem substTermBound_eval (z v B : V) :
  (V ⊧/![z,v,B] substTermBoundDef.val) ↔
    (IsUTermVec ℒₒᵣ (len v) v →
      ∃ a < B, ∃ k < B, ∃ h < B, termSubstVec ℒₒᵣ (len v) z v < B ∧
        V ⊧/![a,k,h,0,z,v,termSubstVec ℒₒᵣ (len v) z v] vectorCertificate.val) := by
  simp [substTermBoundDef, Semiformula.Evalb, Matrix.comp_vecCons', Matrix.constant_eq_singleton,
    Function.comp_def, Matrix.empty_eq, and_assoc, and_left_comm, and_comm]
  constructor
  · intro h hv
    obtain ⟨hb,a,ha,k,hk,c,hc,he⟩ := h hv
    exact ⟨a,ha,k,hk,c,hc,hb,he⟩
  · intro h hv
    obtain ⟨a,ha,k,hk,c,hc,hb,he⟩ := h hv
    exact ⟨hb,a,ha,k,hk,c,hc,he⟩

theorem substBinderBound_eval (z B : V) :
    (V ⊧/![z,B] substBinderBoundDef.val) ↔
      (qVec ℒₒᵣ z < B ∧ ∃ a < B, ∃ k < B, ∃ h < B,
        V ⊧/![a,k,h,z,qVec ℒₒᵣ z] binderLiftCertificate.val) := by
  simp [substBinderBoundDef, Semiformula.Evalb, Matrix.comp_vecCons', Matrix.constant_eq_singleton,
    Function.comp_def]


noncomputable def substWindowBoundDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “D z B. ∃ n, !lenDef n z ∧ (!(isUTermVec ℒₒᵣ).pi n z →
    !substBinderBoundDef z B ∧ ∀ v < D, !substTermBoundDef z v B)”

def TermBound (z v B : V) : Prop :=
  IsUTermVec ℒₒᵣ (len v) v →
    ∃ a < B, ∃ k < B, ∃ h < B, termSubstVec ℒₒᵣ (len v) z v < B ∧
      V ⊧/![a,k,h,0,z,v,termSubstVec ℒₒᵣ (len v) z v] vectorCertificate.val

def BinderBound (z B : V) : Prop :=
    qVec ℒₒᵣ z < B ∧ ∃ a < B, ∃ k < B, ∃ h < B,
      V ⊧/![a,k,h,z,qVec ℒₒᵣ z] binderLiftCertificate.val

def WindowBound (D z B : V) : Prop :=
  IsUTermVec ℒₒᵣ (len z) z → BinderBound z B ∧ ∀ v < D, TermBound z v B

private theorem substWindowBound_eval (D z B : V) :
    (V ⊧/![D,z,B] substWindowBoundDef.val) ↔ WindowBound D z B := by
  unfold WindowBound
  simp [substWindowBoundDef, Semiformula.Evalb, Matrix.comp_vecCons',
    Matrix.constant_eq_singleton, Function.comp_def,
    show ∀ z v B : V, (V ⊧/![z,v,B] substTermBoundDef.val) ↔ TermBound z v B from substTermBound_eval,
    show ∀ z B : V, (V ⊧/![z,B] substBinderBoundDef.val) ↔ BinderBound z B from substBinderBound_eval]

private theorem TermBound.mono {z v b B : V} (h : TermBound z v b) (hb : b ≤ B) :
    TermBound z v B := by
  intro hv
  obtain ⟨a,ha,k,hk,c,hc,hu,he⟩ := h hv
  exact ⟨a,ha.trans_le hb,k,hk.trans_le hb,c,hc.trans_le hb,hu.trans_le hb,he⟩

private theorem BinderBound.mono {z b B : V} (h : BinderBound z b) (hb : b ≤ B) :
    BinderBound z B := by
  obtain ⟨hu,a,ha,k,hk,c,hc,he⟩ := h
  exact ⟨hu.trans_le hb,a,ha.trans_le hb,k,hk.trans_le hb,c,hc.trans_le hb,he⟩

private theorem WindowBound.mono {D z b B : V} (h : WindowBound D z b) (hb : b ≤ B) :
    WindowBound D z B := by
  intro hz
  obtain ⟨hu,ht⟩ := h hz
  exact ⟨hu.mono hb,fun v hv => (ht v hv).mono hb⟩

private theorem boundFour (a k h u : V) : ∃ B : V, a < B ∧ k < B ∧ h < B ∧ u < B := by
  let b := max (max a k) (max h u)
  refine ⟨b+1,lt_succ_iff_le.mpr ?_,lt_succ_iff_le.mpr ?_,
    lt_succ_iff_le.mpr ?_,lt_succ_iff_le.mpr ?_⟩
  · exact (le_max_left a k).trans (le_max_left _ _)
  · exact (le_max_right a k).trans (le_max_left _ _)
  · exact (le_max_left h u).trans (le_max_right _ _)
  · exact (le_max_right h u).trans (le_max_right _ _)

private theorem exists_termBound (z v : V) : ∃ B : V, TermBound z v B := by
  by_cases hv : IsUTermVec ℒₒᵣ (len v) v
  · let u := termSubstVec ℒₒᵣ (len v) z v
    obtain ⟨a,k,h,he⟩ := (termSubstVecCertificate_iff (len v) z v u hv).mpr rfl
    obtain ⟨B,ha,hk,hh,hu⟩ := boundFour a k h u
    exact ⟨B,fun _ => ⟨a,ha,k,hk,h,hh,hu,he⟩⟩
  · exact ⟨0,fun hc => (hv hc).elim⟩

private theorem exists_binderBound (z : V) (hz : IsUTermVec ℒₒᵣ (len z) z) :
    ∃ B : V, BinderBound z B := by
  let u := qVec ℒₒᵣ z
  obtain ⟨a,k,h,he⟩ := (binderLiftCertificate_iff z u hz).mpr rfl
  obtain ⟨B,ha,hk,hh,hu⟩ := boundFour a k h u
  exact ⟨B,hu,a,ha,k,hk,h,hh,he⟩

private theorem exists_windowBound (D z : V) : ∃ B : V, WindowBound D z B := by
  by_cases hz : IsUTermVec ℒₒᵣ (len z) z
  · let hD : 𝚺ᴬ₁-Relation₃[V] TermBound via substTermBoundDef := .mk fun v => by
      have e := Matrix.fun_eq_vec_three v
      change (V ⊧/v substTermBoundDef.val) ↔ TermBound (v 0) (v 1) (v 2)
      simpa only [TermBound, ← e] using substTermBound_eval (v 0) (v 1) (v 2)
    have : 𝚺ᴬ₁.DefinableRel₃ (@TermBound V _ _) := hD.to_definable
    have hR : 𝚺ᴬ₁.DefinableRel (TermBound z : V → V → Prop) := by definability
    obtain ⟨A,hA⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR D
      (fun v _ => exists_termBound z v)
    obtain ⟨B,hB⟩ := exists_binderBound z hz
    refine ⟨max A B,fun _ => ⟨hB.mono (le_max_right _ _),?_⟩⟩
    intro v hv
    obtain ⟨b,hb,e⟩ := hA v hv
    exact e.mono (hb.le.trans (le_max_left _ _))
  · exact ⟨0,fun h => (hz h).elim⟩

theorem nativeSubstUniformBounds (D : V) :
    ∃ B : V, ∀ z < D, WindowBound D z B := by
  let hD : 𝚺ᴬ₁-Relation₃[V] WindowBound via substWindowBoundDef := .mk fun v => by
    have e := Matrix.fun_eq_vec_three v
    change (V ⊧/v substWindowBoundDef.val) ↔ WindowBound (v 0) (v 1) (v 2)
    simpa only [← e] using substWindowBound_eval (v 0) (v 1) (v 2)
  have : 𝚺ᴬ₁.DefinableRel₃ (@WindowBound V _ _) := hD.to_definable
  have hR : 𝚺ᴬ₁.DefinableRel (WindowBound D : V → V → Prop) := by definability
  obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR D
    (fun z _ => exists_windowBound D z)
  refine ⟨B,?_⟩
  intro z hz
  obtain ⟨b,hb,e⟩ := hB z hz
  exact e.mono hb.le
#print axioms substTermBound_eval
#print axioms substBinderBound_eval
#print axioms nativeSubstUniformBounds
end
end TruthLib.RigidityFullReflection
