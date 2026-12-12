import TruthLib.RigidityFormulaSubstitutionAtom
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
import Foundation.FirstOrder.Arithmetic.HFS.PRF

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] vectorCertificate binderLiftCertificate
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

def substRowConstant : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “C B w p y. (!qqVerumDef p ∧ !qqVerumDef y) ∨ (!qqFalsumDef p ∧ !qqFalsumDef y)”

def substRowBinary : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “C B w p y. (∃ a < p, ∃ b < p, ∃ u < C, ∃ v < C, !qqAndDef p a b ∧
      :⟪w,a,u⟫:∈ C ∧ :⟪w,b,v⟫:∈ C ∧ !qqAndDef y u v) ∨ (∃ a < p, ∃ b < p, ∃ u < C, ∃ v < C, !qqOrDef p a b ∧
      :⟪w,a,u⟫:∈ C ∧ :⟪w,b,v⟫:∈ C ∧ !qqOrDef y u v)”

def substRowBinder : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “C B w p y. (∃ a < p, ∃ u < C, ∃ z < B, ∃ A < B, ∃ K < B, ∃ H < B, !qqAllDef p a ∧
      !binderLiftCertificate A K H w z ∧ :⟪z,a,u⟫:∈ C ∧ !qqAllDef y u) ∨ (∃ a < p, ∃ u < C, ∃ z < B, ∃ A < B, ∃ K < B, ∃ H < B, !qqExsDef p a ∧
      !binderLiftCertificate A K H w z ∧ :⟪z,a,u⟫:∈ C ∧ !qqExsDef y u)”

def substRow : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “C B w p y. !substRowAtom C B w p y ∨ !substRowConstant C B w p y ∨
    !substRowBinary C B w p y ∨ !substRowBinder C B w p y”

def substCertificate : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “C B w p y. :⟪w,p,y⟫:∈ C ∧
    ∀ i < C, i ∈ C → ∃ z <⁺ i, ∃ j <⁺ i, ∃ a <⁺ i, ∃ u <⁺ i,
      !pairDef i z j ∧ !pairDef j a u ∧ !substRow C B z a u”


section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem substRows_sound (C B : V)
    (hC : ∀ w a u : V, ⟪w,a,u⟫ ∈ C → V ⊧/![C,B,w,a,u] substRow.val) :
    ∀ p : V, IsUFormula ℒₒᵣ p → ∀ w y : V, IsUTermVec ℒₒᵣ (len w) w →
      ⟪w,p,y⟫ ∈ C → y = subst ℒₒᵣ w p := by
  apply IsUFormula.induction1 (L := ℒₒᵣ) 𝚷
    (P := fun p : V => ∀ w y : V, IsUTermVec ℒₒᵣ (len w) w → ⟪w,p,y⟫ ∈ C →
      y = subst ℒₒᵣ w p) (by definability)
  · intro k R v hR hv w y hw hy
    have h := hC _ _ _ hy
    simp [substRow,substRowAtom,substRowConstant,substRowBinary,substRowBinder, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨u,_,A,_,K,_,H,_,he,hy'⟩ := h.2.2.2
    have hvec : V ⊧/![A,K,H,0,w,v,u] vectorCertificate.val := by
      unfold Semiformula.Evalb
      convert he using 2
      simp [funext_iff, Fin.forall_fin_succ, Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      change (0 : V) = 0
      rfl
    have e := (termSubstVecCertificate_iff k w v u hv).mp ⟨A,K,H,hvec⟩
    have hh : y = ^rel k R u := hy'
    exact hh.trans (by rw [substs_rel hR hv,e])
  · intro k R v hR hv w y hw hy
    have h := hC _ _ _ hy
    simp [substRow,substRowAtom,substRowConstant,substRowBinary,substRowBinder, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨u,_,A,_,K,_,H,_,he,hy'⟩ := h.2.2.2
    have hvec : V ⊧/![A,K,H,0,w,v,u] vectorCertificate.val := by
      unfold Semiformula.Evalb
      convert he using 2
      simp [funext_iff, Fin.forall_fin_succ, Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
      change (0 : V) = 0
      rfl
    have e := (termSubstVecCertificate_iff k w v u hv).mp ⟨A,K,H,hvec⟩
    have hh : y = ^nrel k R u := hy'
    exact hh.trans (by rw [substs_nrel hR hv,e])
  · intro w y _ hy
    have h := hC _ _ _ hy
    simp [substRow,substRowAtom,substRowConstant,substRowBinary,substRowBinder, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    rw [substs_verum]
    exact h
  · intro w y _ hy
    have h := hC _ _ _ hy
    simp [substRow,substRowAtom,substRowConstant,substRowBinary,substRowBinder, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    rw [substs_falsum]
    exact h
  · intro a b ha hb iha ihb w y hw hy
    have h := hC _ _ _ hy
    simp [substRow,substRowAtom,substRowConstant,substRowBinary,substRowBinder, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,_,u,_,v,_,hu,hv,rfl⟩ := h
    change u ^⋏ v = subst ℒₒᵣ w (a ^⋏ b)
    rw [substs_and ha hb,iha _ _ hw hu,ihb _ _ hw hv]
  · intro a b ha hb iha ihb w y hw hy
    have h := hC _ _ _ hy
    simp [substRow,substRowAtom,substRowConstant,substRowBinary,substRowBinder, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,_,u,_,v,_,hu,hv,rfl⟩ := h
    change u ^⋎ v = subst ℒₒᵣ w (a ^⋎ b)
    rw [substs_or ha hb,iha _ _ hw hu,ihb _ _ hw hv]
  · intro a ha ih w y hw hy
    have h := hC _ _ _ hy
    simp [substRow,substRowAtom,substRowConstant,substRowBinary,substRowBinder, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,u,_,z,_,A,_,K,_,H,_,he,hu,rfl⟩ := h
    have hvec : V ⊧/![A,K,H,w,z] binderLiftCertificate.val := by
      unfold Semiformula.Evalb
      convert he using 2
      simp [funext_iff, Fin.forall_fin_succ, Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    have e := (binderLiftCertificate_iff w z hw).mp ⟨A,K,H,hvec⟩
    subst z
    have hq : IsUTermVec ℒₒᵣ (len (qVec ℒₒᵣ w)) (qVec ℒₒᵣ w) := by
      rw [len_qVec hw]
      exact hw.isSemitermVec.qVec.isUTerm
    change ^∀ u = subst ℒₒᵣ w (^∀ a)
    rw [substs_all ha,ih _ _ hq hu]
  · intro a ha ih w y hw hy
    have h := hC _ _ _ hy
    simp [substRow,substRowAtom,substRowConstant,substRowBinary,substRowBinder, Semiformula.Evalb, qqRel, qqNRel, qqVerum, qqFalsum, qqAnd, qqOr, qqAll, qqExs] at h
    obtain ⟨_,u,_,z,_,A,_,K,_,H,_,he,hu,rfl⟩ := h
    have hvec : V ⊧/![A,K,H,w,z] binderLiftCertificate.val := by
      unfold Semiformula.Evalb
      convert he using 2
      simp [funext_iff, Fin.forall_fin_succ, Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    have e := (binderLiftCertificate_iff w z hw).mp ⟨A,K,H,hvec⟩
    subst z
    have hq : IsUTermVec ℒₒᵣ (len (qVec ℒₒᵣ w)) (qVec ℒₒᵣ w) := by
      rw [len_qVec hw]
      exact hw.isSemitermVec.qVec.isUTerm
    change ^∃ u = subst ℒₒᵣ w (^∃ a)
    rw [substs_ex ha,ih _ _ hq hu]



attribute [local irreducible] substRow

theorem substCertificate_eval (C B w p y : V) :
    (V ⊧/![C,B,w,p,y] substCertificate.val) ↔
    ⟪w,p,y⟫ ∈ C ∧ (∀ z a u : V, ⟪z,a,u⟫ ∈ C → V ⊧/![C,B,z,a,u] substRow.val) ∧
       (∀ i ∈ C, ∃ z a u : V, i = ⟪z,a,u⟫) := by
  simp [substCertificate, Semiformula.Evalb]
  intro _
  constructor
  · intro hr
    refine ⟨fun z a u h => ?_,fun i hi => ?_⟩
    · obtain ⟨z',_,q,v,_,_,_,he,h'⟩ := hr _ (lt_of_mem h) h
      obtain ⟨rfl,e⟩ := pair_ext_iff.mp he
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp e
      convert h' using 2
      simp [funext_iff, Fin.forall_fin_succ, Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    · obtain ⟨z,_,a,u,_,_,_,he,_⟩ := hr i (lt_of_mem hi) hi
      exact ⟨z,a,u,he⟩
  · rintro ⟨hr,hm⟩ i _ hi
    obtain ⟨z,a,u,rfl⟩ := hm i hi
    refine ⟨z,by simp,a,u,by simp,(le_pair_left _ _).trans (le_pair_right _ _),
      (le_pair_right _ _).trans (le_pair_right _ _),rfl,?_⟩
    have hz := hr z a u hi
    convert hz using 2
    simp [funext_iff, Fin.forall_fin_succ, Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton]




theorem substCertificate_sound (C B w p y : V) (hp : IsUFormula ℒₒᵣ p)
    (hw : IsUTermVec ℒₒᵣ (len w) w) (h : V ⊧/![C,B,w,p,y] substCertificate.val) :
    y = subst ℒₒᵣ w p := by
  obtain ⟨hm,hr,_⟩ := (substCertificate_eval C B w p y).mp h
  exact substRows_sound C B hr p hp w y hw hm
end
end TruthLib.RigidityFullReflection
