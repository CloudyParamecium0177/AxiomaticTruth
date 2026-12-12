import PropSnd.Witness.Normalize
import PropSnd.Witness.Assignment
import Foundation.FirstOrder.Bootstrapping.Syntax.Term.Functions

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Witness
open Code (value)
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Even names reserve the enclosing binders. Odd names reserve all free
variables, independently of the depth of the occurrence. -/
private def namedTermBlueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma “y z d. ∃ r, !subDef r d (z+1) ∧ y = (r*2)*4+1”
  fvar := .mkSigma “y z d. y = (z*2+1)*4+1”
  func := .mkSigma “y k f v w d.
    (k = 0 ∧ ((f = 0 ∧ y = 0) ∨ (f ≠ 0 ∧ y = 2))) ∨
    (k ≠ 0 ∧ ∃ l r lr, !nthDef l w 0 ∧ !nthDef r w 1 ∧ !pairDef lr l r ∧
      ((f = 0 ∧ y = lr*4+3) ∨ (f ≠ 0 ∧ y = lr*4+4)))”

private noncomputable def namedTermConstruction : Language.TermRec.Construction V namedTermBlueprint where
  bvar v z := Code.variableTerm ((v 0 - (z+1))*2)
  fvar _ z := Code.variableTerm (z*2+1)
  func _ k f _ w := if k = 0 then (if f = 0 then 0 else 2) else
    (if f = 0 then Code.add w.[0] w.[1] else Code.mul w.[0] w.[1])
  bvar_defined := .mk fun v => by simp [namedTermBlueprint, Code.variableTerm]
  fvar_defined := .mk fun v => by simp [namedTermBlueprint, Code.variableTerm]
  func_defined := .mk fun v => by
    classical
    by_cases hk : v 1 = 0 <;> by_cases hf : v 2 = 0 <;> simp [namedTermBlueprint,hk,hf,Code.add,Code.mul]

/-- The actual decoder for terms (not yet the formula/derivation decoder). -/
noncomputable def foundationNamedTerm (d t : V) : V := namedTermConstruction.result ℒₒᵣ ![d] t

@[simp] theorem foundationNamedTerm_bvar (d z : V) :
    foundationNamedTerm d (^#z) = Code.variableTerm ((d-(z+1))*2) := by
  simp [foundationNamedTerm, namedTermConstruction]

@[simp] theorem foundationNamedTerm_fvar (d z : V) :
    foundationNamedTerm d (^&z) = Code.variableTerm (z*2+1) := by
  simp [foundationNamedTerm, namedTermConstruction]

theorem foundationNamedTerm_arity {d k f w : V} (hf : (ℒₒᵣ).IsFunc k f)
    (hw : IsUTermVec ℒₒᵣ k w) :
    foundationNamedTerm d (^func k f w) =
      if k = 0 then (if f = 0 then 0 else 2) else
        (if f = 0 then Code.add (foundationNamedTerm d w.[0]) (foundationNamedTerm d w.[1])
        else Code.mul (foundationNamedTerm d w.[0]) (foundationNamedTerm d w.[1])) := by
  unfold foundationNamedTerm
  rw [namedTermConstruction.result_func' hf hw]
  change (if k = 0 then (if f = 0 then 0 else 2) else _) = _
  by_cases hk : k = 0
  · simp [hk]
  · have ht : k = 2 := by
      rcases (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf) with h | h | h | h
      · exact (hk h.1).elim
      · exact (hk h.1).elim
      · exact h.1
      · exact h.1
    rw [if_neg hk, if_neg hk, namedTermConstruction.nth_resultVec ℒₒᵣ ![d] hw (by simp [ht] : (0 : V) < k),
      namedTermConstruction.nth_resultVec ℒₒᵣ ![d] hw (by simp [ht] : (1 : V) < k)]

open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral qqAdd numeral_uterm)

noncomputable def foundationNamedTermGraph : 𝚺₁.Semisentence 3 :=
  (namedTermBlueprint.result ℒₒᵣ).rew (Rew.subst ![#0,#2,#1])

instance foundationNamedTerm_defined : 𝚺₁-Function₂ (foundationNamedTerm : V → V → V)
    via foundationNamedTermGraph := .mk fun v => by
  have h := namedTermConstruction.result_graphDef (L := ℒₒᵣ) (![v 0,v 2,v 1] : Fin 3 → V)
  simp [foundationNamedTermGraph, foundationNamedTerm]
  have he : (fun i : Fin 3 => Semiterm.val (standardModel V) v Empty.elim
      (![ #0, #2, #1 ] i)) = ![v 0,v 2,v 1] := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => i.elim0) k) j) i
    all_goals simp
  rw [he]
  simpa using h

instance foundationNamedTerm_definable : 𝚺₁-Function₂ (foundationNamedTerm : V → V → V) :=
  foundationNamedTerm_defined.to_definable

@[simp] theorem foundationNamedTerm_zero (d : V) :
    foundationNamedTerm d (↑LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.zero : V) = 0 := by
  simp [LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.zero, qqFuncN_eq_qqFunc,
    LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.qqFunc_absolute, LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.coe_zeroIndex_eq]
  rw [foundationNamedTerm_arity (by simpa only [LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.coe_zeroIndex_eq] using (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.LOR_func_zeroIndex (V := V))) (by simp)]
  simp

@[simp] theorem foundationNamedTerm_one (d : V) :
    foundationNamedTerm d (↑LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.one : V) = 2 := by
  simp [LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.one, qqFuncN_eq_qqFunc,
    LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.qqFunc_absolute, LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.coe_oneIndex_eq]
  rw [foundationNamedTerm_arity (by simp [← LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.coe_oneIndex_eq]) (by simp)]
  simp

@[simp] theorem foundationNamedTerm_add (d : V) {t u : V}
    (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    foundationNamedTerm d (qqAdd t u) =
      Code.add (foundationNamedTerm d t) (foundationNamedTerm d u) := by
  unfold qqAdd
  rw [foundationNamedTerm_arity (by simp)
    (show IsUTermVec ℒₒᵣ 2 (t ∷ u ∷ (0 : V)) from by simp [ht,hu])]
  simp [LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.coe_addIndex_eq]

set_option maxHeartbeats 1000000 in
/-- Foundation's own numerals need not translate literally to successor
numerals. For every internal value their decoded names are closed and
have the same value, which is exactly what the regularity bridge needs. -/
theorem foundationNamedTerm_numeral (d : V) : ∀ a : V,
    Code.ClosedTerm (foundationNamedTerm d (numeral a)) ∧
    value (foundationNamedTerm d (numeral a)) = a := by
  intro a
  induction a using paInd
  · unfold Code.ClosedTerm
    definability
  case z => simp [closed_zero']
  case step a ih =>
    rcases eq_or_lt_of_le (zero_le a) with rfl | hp
    · have h : Code.ClosedTerm (Code.succ (0 : V)) ∧ value (Code.succ 0 : V) = 1 :=
        ⟨(closed_succ_iff _).mpr closed_zero', by simp⟩
      simpa [Code.succ] using h
    · have ho : IsUTerm ℒₒᵣ (↑LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.one : V) := by
        simpa only [LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.numeral_one] using (numeral_uterm (1 : V))
      rw [LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.numeral_succ_pos hp,
        foundationNamedTerm_add _ (numeral_uterm _) ho, foundationNamedTerm_one]
      have h : Code.ClosedTerm (2 : V) ∧ value (2 : V) = 1 := by
        have hc : Code.ClosedTerm (Code.succ (0 : V)) ∧ value (Code.succ 0 : V) = 1 :=
          ⟨(closed_succ_iff _).mpr closed_zero', by simp⟩
        simpa [Code.succ] using hc
      exact ⟨(closed_add_iff _ _).mpr ⟨ih.1,h.1⟩, by simp [ih.2,h.2]⟩

end PropSnd.Reflection
