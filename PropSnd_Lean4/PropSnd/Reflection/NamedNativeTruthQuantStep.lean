import PropSnd.Reflection.NamedNativeTruthOpening
import PropSnd.NumeralRule.NamedFormulaInstantiate
import PropSnd.Reflection.NamedNativeTruthOldOpening
import PropSnd.Reflection.NamedNativeTruthEnvs

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Witness PropSnd.Hilbert
open PropSnd.NumeralRule NamedEncode NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem named_native_open_fresh_above {p y : V} (hp : IsUFormula ℒₒᵣ p)
    (hcap : (p+len (foundationEnvPush (0:V))+1)*4 ≤ y*2+1) :
    Code.replace (y*2+1) 0 (foundationEnvFormula (foundationEnvPush (0:V)) p) =
      foundationEnvFormula (foundationEnvPush (0:V)) p := by
  apply foundationEnvFormula_above p hp _ _ hcap
  intro i
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · have hne := evenName_ne_odd (foundationEnvTemp_mod (0:V)) y
    simp [foundationEnvPush,hne]
  · simp [foundationEnvPush]

/-- Semantic descent for a quantified old code. It uses a single fresh
variable instance; the assignment coordinate, not the syntax, varies with
the quantifier value. The compiler equation comes from the actual native
abstraction and instantiation theorem. -/
theorem named_native_quant_step {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p x y e f : V}
    (hy : p < y)
    (h : ∀ z, lookupE f (z*2+1) = lookupE e z)
    (hheight : formulaComplexity ℒₒᵣ (abstractFree 0 x (encodeFormula p))*4 < y*2+1)
    (hcap : (abstractFree 0 x (encodeFormula p)+len (foundationEnvPush (0:V))+1)*4 ≤ y*2+1)
    (ih : ∀ u v : V, (∀ z, lookupE v (z*2+1) = lookupE u z) →
      (Dx (Dof T) (foundationEnvFormula 0 (encodeFormula (Code.replace x (Code.variableTerm y) p))) v ↔
        Dx (Dof T) (Code.replace x (Code.variableTerm y) p) u)) :
    Dx (Dof T) (foundationEnvFormula 0 (encodeFormula (Code.allQ x p))) f ↔
      Dx (Dof T) (Code.allQ x p) e := by
  have hh := abstractFree_arity x (encode_signed p).1
  have hs : IsSemiformula ℒₒᵣ 1 (abstractFree 0 x (encodeFormula p)) := by
    simpa using hh
  rw [show encodeFormula (Code.allQ x p) = qqAll (abstractFree 0 x (encodeFormula p)) by
    simp [encodeFormula,formulaPair_allQ]]
  rw [named_native_all_open cl ind hs hheight (named_native_open_fresh_above hs.isUFormula hcap),
    instantiate_encodeFormula_freshName x y p hy.le,Dx_allQ (Dof_clauses ((wclauses_num_iff T).mpr cl))]
  exact forall_congr' fun a =>
    (ih _ _ (native_odd_env_update h y a)).trans (old_safeFresh_open cl ind hy a)

/-- One common fresh coordinate always exists internally. Only its name
is chosen; there is no choice over possible quantifier values. -/
theorem named_native_exists_quant_name (p x : V) :
    ∃ y, p < y ∧
      formulaComplexity ℒₒᵣ (abstractFree 0 x (encodeFormula p))*4 < y*2+1 ∧
      (abstractFree 0 x (encodeFormula p)+len (foundationEnvPush (0:V))+1)*4 ≤ y*2+1 := by
  let q := abstractFree 0 x (encodeFormula p)
  let C := formulaComplexity ℒₒᵣ q * 4
  let B := (q+len (foundationEnvPush (0:V))+1)*4
  let y := (p+C+B)+1
  have hyy : y ≤ y*2+1 := by
    have h : y*1 ≤ y*2 := mul_le_mul_of_nonneg_left (by simp) (zero_le y)
    exact (by simpa using h : y ≤ y*2).trans le_self_add
  refine ⟨y,?_,?_,?_⟩
  · apply lt_of_le_of_lt _ (lt_add_one _)
    exact (le_self_add : p ≤ p+C).trans le_self_add
  · apply (lt_of_le_of_lt _ (lt_add_one _)).trans_le hyy
    exact (le_add_self : C ≤ p+C).trans le_self_add
  · exact (le_add_self : B ≤ p+C+B).trans (le_self_add.trans hyy)

end PropSnd.Reflection
