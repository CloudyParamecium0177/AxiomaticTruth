import PropSnd.NumeralRule.NamedFormulaInstantiate
import PropSnd.NumeralRule.NativeAbstractionNeg

namespace PropSnd.NumeralRule.NativeFixedNormalize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NamedEncode NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- External finite stack of distinct old names, innermost first. Its action
is on actual native internal codes at the specified binder offset. -/
def capTerm (d : V) : List V → V → V
  | [], t => t
  | x::xs, t => capTerm (d+1) xs (absTerm d x t)

def capFormula (d : V) : List V → V → V
  | [], p => p
  | x::xs, p => capFormula (d+1) xs (abstractFree d x p)

theorem capTerm_arity {d t : V} (xs : List V) (ht : IsSemiterm ℒₒᵣ d t) :
    IsSemiterm ℒₒᵣ (d + xs.length) (capTerm d xs t) := by
  induction xs generalizing d t with
  | nil => simpa [capTerm] using ht
  | cons x xs ih => simpa [capTerm,add_assoc,add_comm,add_left_comm] using ih (absTerm_arity x ht)

theorem capFormula_arity {d p : V} (xs : List V) (hp : IsSemiformula ℒₒᵣ d p) :
    IsSemiformula ℒₒᵣ (d + xs.length) (capFormula d xs p) := by
  induction xs generalizing d p with
  | nil => simpa [capFormula] using hp
  | cons x xs ih => simpa [capFormula,add_assoc,add_comm,add_left_comm] using ih (abstractFree_arity x hp)

@[simp] theorem capTerm_bvar (d z : V) (xs : List V) : capTerm d xs (^#z) = ^#z := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp [capTerm,ih]

@[simp] theorem capTerm_num (d a : V) (xs : List V) :
    capTerm d xs (successorNumeral a) = successorNumeral a := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp [capTerm,abstraction_successorNumeral,ih]

theorem capTerm_fvar_shift (d z : V) (xs : List V) :
    capTerm (d+1) xs (^&z) = termBShift ℒₒᵣ (capTerm d xs (^&z)) := by
  induction xs generalizing d with
  | nil => simp [capTerm]
  | cons x xs ih =>
    by_cases h : z=x
    · simp [capTerm,absTerm_fvar,h]
    · simp [capTerm,absTerm_fvar,h,ih]

theorem capFormula_all {d p : V} (xs : List V) (hp : IsSemiformula ℒₒᵣ (d+1) p) :
    capFormula d xs (^∀ p) = ^∀ (capFormula (d+1) xs p) := by
  induction xs generalizing d p with
  | nil => rfl
  | cons x xs ih =>
    simp only [capFormula, abstractFree_all _ _ hp.isUFormula]
    exact ih (abstractFree_arity x hp)

theorem capFormula_ex {d p : V} (xs : List V) (hp : IsSemiformula ℒₒᵣ (d+1) p) :
    capFormula d xs (^∃ p) = ^∃ (capFormula (d+1) xs p) := by
  induction xs generalizing d p with
  | nil => rfl
  | cons x xs ih =>
    simp only [capFormula, abstractFree_ex _ _ hp.isUFormula]
    exact ih (abstractFree_arity x hp)

theorem capFormula_and {d p q : V} (xs : List V)
    (hp : IsSemiformula ℒₒᵣ d p) (hq : IsSemiformula ℒₒᵣ d q) :
    capFormula d xs (p ^⋏ q) = capFormula d xs p ^⋏ capFormula d xs q := by
  induction xs generalizing d p q with
  | nil => rfl
  | cons x xs ih =>
    simp only [capFormula,abstractFree_and _ _ hp.isUFormula hq.isUFormula]
    exact ih (abstractFree_arity x hp) (abstractFree_arity x hq)

theorem capFormula_or {d p q : V} (xs : List V)
    (hp : IsSemiformula ℒₒᵣ d p) (hq : IsSemiformula ℒₒᵣ d q) :
    capFormula d xs (p ^⋎ q) = capFormula d xs p ^⋎ capFormula d xs q := by
  induction xs generalizing d p q with
  | nil => rfl
  | cons x xs ih =>
    simp only [capFormula,abstractFree_or _ _ hp.isUFormula hq.isUFormula]
    exact ih (abstractFree_arity x hp) (abstractFree_arity x hq)

theorem capFormula_neg {d p : V} (xs : List V) (hp : IsSemiformula ℒₒᵣ d p) :
    capFormula d xs (neg ℒₒᵣ p) = neg ℒₒᵣ (capFormula d xs p) := by
  induction xs generalizing d p with
  | nil => rfl
  | cons x xs ih =>
    simp only [capFormula,abstractFree_neg _ hp]
    exact ih (abstractFree_arity x hp)

theorem capTerm_const (d f : V) (xs : List V) (hf : (ℒₒᵣ).IsFunc 0 f) :
    capTerm d xs (^func 0 f 0) = ^func 0 f 0 := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    have hv : IsUTermVec ℒₒᵣ 0 (0:V) := by simp
    have h : absTerms d x 0 (0:V) = 0 :=
      nth_ext' 0 (absTerms_len d x hv) (by simp) (by simp)
    rw [capTerm,absTerm_func d x hf hv,h,ih]

private theorem absPair (d x t u : V) (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    absTerms d x 2 (?[t,u]) = ?[absTerm d x t,absTerm d x u] := by
  have hh : IsUTermVec ℒₒᵣ (2:V) (?[t,u]) := by simp [ht,hu]
  apply nth_ext' (2:V) (absTerms_len d x hh) (by simp [one_add_one_eq_two])
  intro j hj
  rw [absTerms_nth d x hh hj]
  rcases zero_or_succ j with rfl | ⟨j,rfl⟩
  · simp
  · have hj' : j + 1 < (1:V) + 1 := by rwa [one_add_one_eq_two]
    have : j = 0 := by simpa using hj'
    subst j
    simp

theorem capTerm_add {d t u : V} (xs : List V)
    (ht : IsSemiterm ℒₒᵣ d t) (hu : IsSemiterm ℒₒᵣ d u) :
    capTerm d xs (qqAdd t u) = qqAdd (capTerm d xs t) (capTerm d xs u) := by
  induction xs generalizing d t u with
  | nil => rfl
  | cons x xs ih =>
    have ht' := ht.isUTerm
    have hu' := hu.isUTerm
    have he : absTerm d x (qqAdd t u) = qqAdd (absTerm d x t) (absTerm d x u) := by
      simp [qqAdd,absTerm_func,absPair d x t u ht' hu',ht',hu']
    simpa [capTerm,he] using ih (absTerm_arity x ht) (absTerm_arity x hu)

theorem capTerm_mul {d t u : V} (xs : List V)
    (ht : IsSemiterm ℒₒᵣ d t) (hu : IsSemiterm ℒₒᵣ d u) :
    capTerm d xs (qqMul t u) = qqMul (capTerm d xs t) (capTerm d xs u) := by
  induction xs generalizing d t u with
  | nil => rfl
  | cons x xs ih =>
    have ht' := ht.isUTerm
    have hu' := hu.isUTerm
    have he : absTerm d x (qqMul t u) = qqMul (absTerm d x t) (absTerm d x u) := by
      simp [qqMul,absTerm_func,absPair d x t u ht' hu',ht',hu']
    simpa [capTerm,he] using ih (absTerm_arity x ht) (absTerm_arity x hu)

theorem capFormula_eq {d t u : V} (xs : List V)
    (ht : IsSemiterm ℒₒᵣ d t) (hu : IsSemiterm ℒₒᵣ d u) :
    capFormula d xs (qqEQ t u) = qqEQ (capTerm d xs t) (capTerm d xs u) := by
  induction xs generalizing d t u with
  | nil => rfl
  | cons x xs ih =>
    have ht' := ht.isUTerm
    have hu' := hu.isUTerm
    have he : abstractFree d x (qqEQ t u) = qqEQ (absTerm d x t) (absTerm d x u) := by
      rw [qqEQ,abstractFree_rel _ _ LOR_rel_eqIndex (by simp [ht',hu']), absPair d x t u ht' hu']
      rfl
    simpa [capFormula,capTerm,he] using ih (absTerm_arity x ht) (absTerm_arity x hu)

theorem capFormula_neq {d t u : V} (xs : List V)
    (ht : IsSemiterm ℒₒᵣ d t) (hu : IsSemiterm ℒₒᵣ d u) :
    capFormula d xs (qqNEQ t u) = qqNEQ (capTerm d xs t) (capTerm d xs u) := by
  induction xs generalizing d t u with
  | nil => rfl
  | cons x xs ih =>
    have ht' := ht.isUTerm
    have hu' := hu.isUTerm
    have he : abstractFree d x (qqNEQ t u) = qqNEQ (absTerm d x t) (absTerm d x u) := by
      rw [qqNEQ,abstractFree_nrel _ _ LOR_rel_eqIndex (by simp [ht',hu']), absPair d x t u ht' hu']
      rfl
    simpa [capFormula,capTerm,he] using ih (absTerm_arity x ht) (absTerm_arity x hu)

end
end PropSnd.NumeralRule.NativeFixedNormalize
