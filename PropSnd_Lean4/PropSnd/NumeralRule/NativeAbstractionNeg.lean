import PropSnd.NumeralRule.NativeAbstraction
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Functions

namespace PropSnd.NumeralRule.NativeAbstraction
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1500000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem abstractFree_verum (d x : V) : abstractFree d x (^⊤ : V) = ^⊤ := by
  simp [abstractFree,formulaConstruction]

theorem abstractFree_falsum (d x : V) : abstractFree d x (^⊥ : V) = ^⊥ := by
  simp [abstractFree,formulaConstruction]

theorem abstractFree_and (d x : V) {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    abstractFree d x (p ^⋏ q) = abstractFree d x p ^⋏ abstractFree d x q := by
  simp [abstractFree,formulaConstruction,hp,hq]

theorem abstractFree_or (d x : V) {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    abstractFree d x (p ^⋎ q) = abstractFree d x p ^⋎ abstractFree d x q := by
  simp [abstractFree,formulaConstruction,hp,hq]

theorem abstractFree_neg {d p : V} (x : V) (hp : IsSemiformula ℒₒᵣ d p) :
    abstractFree d x (neg ℒₒᵣ p) = neg ℒₒᵣ (abstractFree d x p) := by
  apply IsSemiformula.sigma1_structural_induction (L:=ℒₒᵣ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro d k r v hr hv
    rw [neg_rel hr hv.isUTerm, abstractFree_nrel _ _ hr hv.isUTerm,
      abstractFree_rel _ _ hr hv.isUTerm, neg_rel hr (absTerms_arity x hv).isUTerm]
  · intro d k r v hr hv
    rw [neg_nrel hr hv.isUTerm, abstractFree_rel _ _ hr hv.isUTerm,
      abstractFree_nrel _ _ hr hv.isUTerm, neg_nrel hr (absTerms_arity x hv).isUTerm]
  · intro d; simp [abstractFree_verum,abstractFree_falsum]
  · intro d; simp [abstractFree_verum,abstractFree_falsum]
  · intro d p q hp hq h₁ h₂
    have p' := (abstractFree_arity x hp).isUFormula
    have q' := (abstractFree_arity x hq).isUFormula
    rw [neg_and hp.isUFormula hq.isUFormula,
      abstractFree_or _ _ (by simpa using hp.isUFormula) (by simpa using hq.isUFormula),
      h₁,h₂,abstractFree_and _ _ hp.isUFormula hq.isUFormula,neg_and p' q']
  · intro d p q hp hq h₁ h₂
    have p' := (abstractFree_arity x hp).isUFormula
    have q' := (abstractFree_arity x hq).isUFormula
    rw [neg_or hp.isUFormula hq.isUFormula,
      abstractFree_and _ _ (by simpa using hp.isUFormula) (by simpa using hq.isUFormula),
      h₁,h₂,abstractFree_or _ _ hp.isUFormula hq.isUFormula,neg_or p' q']
  · intro d p hp h
    rw [neg_all hp.isUFormula,abstractFree_ex _ _ (by simpa using hp.isUFormula),h,
      abstractFree_all _ _ hp.isUFormula,neg_all (abstractFree_arity x hp).isUFormula]
  · intro d p hp h
    rw [neg_ex hp.isUFormula,abstractFree_all _ _ (by simpa using hp.isUFormula),h,
      abstractFree_ex _ _ hp.isUFormula,neg_ex (abstractFree_arity x hp).isUFormula]

end
end PropSnd.NumeralRule.NativeAbstraction
