import PropSnd.Witness.Normalize
import PropSnd.Witness.Assignment
import Foundation.FirstOrder.Bootstrapping.Syntax.Term.Functions

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Witness
open Code (value)
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- A bound slot contains its assigned target term code. Odd names still
reserve the free variables. -/
private def envTermBlueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma “y z w. !nthDef y w z”
  fvar := .mkSigma “y z d. y = (z*2+1)*4+1”
  func := .mkSigma “y k f v w d.
    (k = 0 ∧ ((f = 0 ∧ y = 0) ∨ (f ≠ 0 ∧ y = 2))) ∨
    (k ≠ 0 ∧ ∃ l r lr, !nthDef l w 0 ∧ !nthDef r w 1 ∧ !pairDef lr l r ∧
      ((f = 0 ∧ y = lr*4+3) ∨ (f ≠ 0 ∧ y = lr*4+4)))”

private noncomputable def envTermConstruction : Language.TermRec.Construction V envTermBlueprint where
  bvar v z := (v 0).[z]
  fvar _ z := Code.variableTerm (z*2+1)
  func _ k f _ w := if k = 0 then (if f = 0 then 0 else 2) else
    (if f = 0 then Code.add w.[0] w.[1] else Code.mul w.[0] w.[1])
  bvar_defined := .mk fun v => by simp [envTermBlueprint]
  fvar_defined := .mk fun v => by simp [envTermBlueprint, Code.variableTerm]
  func_defined := .mk fun v => by
    classical
    by_cases hk : v 1 = 0 <;> by_cases hf : v 2 = 0 <;> simp [envTermBlueprint,hk,hf,Code.add,Code.mul]

/-- The actual decoder for terms (not yet the formula/derivation decoder). -/
noncomputable def foundationEnvTerm (d t : V) : V := envTermConstruction.result ℒₒᵣ ![d] t

@[simp] theorem foundationEnvTerm_bvar (d z : V) :
    foundationEnvTerm d (^#z) = d.[z] := by
  simp [foundationEnvTerm, envTermConstruction]

@[simp] theorem foundationEnvTerm_fvar (d z : V) :
    foundationEnvTerm d (^&z) = Code.variableTerm (z*2+1) := by
  simp [foundationEnvTerm, envTermConstruction]

theorem foundationEnvTerm_arity {d k f w : V} (hf : (ℒₒᵣ).IsFunc k f)
    (hw : IsUTermVec ℒₒᵣ k w) :
    foundationEnvTerm d (^func k f w) =
      if k = 0 then (if f = 0 then 0 else 2) else
        (if f = 0 then Code.add (foundationEnvTerm d w.[0]) (foundationEnvTerm d w.[1])
        else Code.mul (foundationEnvTerm d w.[0]) (foundationEnvTerm d w.[1])) := by
  unfold foundationEnvTerm
  rw [envTermConstruction.result_func' hf hw]
  change (if k = 0 then (if f = 0 then 0 else 2) else _) = _
  by_cases hk : k = 0
  · simp [hk]
  · have ht : k = 2 := by
      rcases (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf) with h | h | h | h
      · exact (hk h.1).elim
      · exact (hk h.1).elim
      · exact h.1
      · exact h.1
    rw [if_neg hk, if_neg hk, envTermConstruction.nth_resultVec ℒₒᵣ ![d] hw (by simp [ht] : (0 : V) < k),
      envTermConstruction.nth_resultVec ℒₒᵣ ![d] hw (by simp [ht] : (1 : V) < k)]

open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral qqAdd numeral_uterm)

noncomputable def foundationEnvTermGraph : 𝚺₁.Semisentence 3 :=
  (envTermBlueprint.result ℒₒᵣ).rew (Rew.subst ![#0,#2,#1])

instance foundationEnvTerm_defined : 𝚺₁-Function₂ (foundationEnvTerm : V → V → V)
    via foundationEnvTermGraph := .mk fun v => by
  have h := envTermConstruction.result_graphDef (L := ℒₒᵣ) (![v 0,v 2,v 1] : Fin 3 → V)
  simp [foundationEnvTermGraph, foundationEnvTerm]
  have he : (fun i : Fin 3 => Semiterm.val (standardModel V) v Empty.elim
      (![ #0, #2, #1 ] i)) = ![v 0,v 2,v 1] := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => i.elim0) k) j) i
    all_goals simp
  rw [he]
  simpa using h

instance foundationEnvTerm_definable : 𝚺₁-Function₂ (foundationEnvTerm : V → V → V) :=
  foundationEnvTerm_defined.to_definable


instance foundationEnvTerm_definable' {Γ : Polarity} {m : ℕ} :
    Γ-[m+1]-Function₂ (foundationEnvTerm : V → V → V) :=
  .of_sigmaOne foundationEnvTerm_definable

/-- Only entries for legal bound slots affect the decoded term. -/
theorem foundationEnvTerm_congr {n t w w' : V} (ht : IsSemiterm ℒₒᵣ n t)
    (h : ∀ i < n, w.[i] = w'.[i]) :
    foundationEnvTerm w t = foundationEnvTerm w' t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact HierarchySymbol.DefinableRel.comp (Γ := 𝚺) (m := 0) (k := 1) (P := Eq) HierarchySymbol.DefinableRel.eq
      (HierarchySymbol.DefinableFunction₂.comp (F := (foundationEnvTerm : V → V → V)) (hF := foundationEnvTerm_definable)
        (HierarchySymbol.DefinableFunction.const w) (HierarchySymbol.DefinableFunction.var (0 : Fin 1)))
      (HierarchySymbol.DefinableFunction₂.comp (F := (foundationEnvTerm : V → V → V)) (hF := foundationEnvTerm_definable)
        (HierarchySymbol.DefinableFunction.const w') (HierarchySymbol.DefinableFunction.var (0 : Fin 1)))
  · intro i hi
    simpa only [foundationEnvTerm_bvar] using h i hi
  · intro i
    simp only [foundationEnvTerm_fvar]
  · intro k f v hf hv ih
    rw [foundationEnvTerm_arity hf hv.isUTerm, foundationEnvTerm_arity hf hv.isUTerm]
    by_cases hk : k = 0
    · simp only [hk, if_pos]
    · have hsize : k = 2 := by
        rcases LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf with h | h | h | h
        · exact (hk h.1).elim
        · exact (hk h.1).elim
        · exact h.1
        · exact h.1
      have h0 : (0 : V) < k := by simp [hsize]
      have h1 : (1 : V) < k := by simp [hsize]
      rw [if_neg hk, if_neg hk, ih 0 h0, ih 1 h1]

/-- Foundation substitution composes with decoding through the exact
image of every substituted bound slot. In particular this statement
allows duplicated terms in either environment. -/
theorem foundationEnvTerm_subst {n m t src dst w : V}
    (ht : IsSemiterm ℒₒᵣ n t) (hw : IsSemitermVec ℒₒᵣ n m w)
    (he : ∀ i < n, foundationEnvTerm dst w.[i] = src.[i]) :
    foundationEnvTerm dst (termSubst ℒₒᵣ w t) = foundationEnvTerm src t := by
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact HierarchySymbol.DefinableRel.comp (Γ := 𝚺) (m := 0) (k := 1) (P := Eq) HierarchySymbol.DefinableRel.eq
      (HierarchySymbol.DefinableFunction₂.comp (F := (foundationEnvTerm : V → V → V)) (hF := foundationEnvTerm_definable)
        (HierarchySymbol.DefinableFunction.const dst)
        (HierarchySymbol.DefinableFunction₂.comp (F := (termSubst (V := V) ℒₒᵣ))
          (HierarchySymbol.DefinableFunction.const w) (HierarchySymbol.DefinableFunction.var (0 : Fin 1))))
      (HierarchySymbol.DefinableFunction₂.comp (F := (foundationEnvTerm : V → V → V)) (hF := foundationEnvTerm_definable)
        (HierarchySymbol.DefinableFunction.const src) (HierarchySymbol.DefinableFunction.var (0 : Fin 1)))
  · intro i hi
    simpa only [termSubst_bvar, foundationEnvTerm_bvar] using he i hi
  · intro i
    simp only [termSubst_fvar, foundationEnvTerm_fvar]
  · intro k f v hf hv ih
    rw [termSubst_func hf hv.isUTerm, foundationEnvTerm_arity hf (hw.termSubstVec hv).isUTerm,
      foundationEnvTerm_arity hf hv.isUTerm]
    by_cases hk : k = 0
    · simp only [hk, if_pos]
    · have hsize : k = 2 := by
        rcases LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf with h | h | h | h
        · exact (hk h.1).elim
        · exact (hk h.1).elim
        · exact h.1
        · exact h.1
      have h0 : (0 : V) < k := by simp [hsize]
      have h1 : (1 : V) < k := by simp [hsize]
      rw [if_neg hk, if_neg hk, nth_termSubstVec hv.isUTerm h0, nth_termSubstVec hv.isUTerm h1, ih 0 h0, ih 1 h1]

end PropSnd.Reflection
