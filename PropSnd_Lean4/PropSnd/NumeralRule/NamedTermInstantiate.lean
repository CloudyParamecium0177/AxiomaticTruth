import PropSnd.NumeralRule.NamedEncodeNumerals
import PropSnd.NumeralRule.NativeAbstraction

namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1500000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem absTerm_qqConst (d x f : V) (hf : (ℒₒᵣ).IsFunc 0 f) :
    absTerm d x (^func 0 f 0) = ^func 0 f 0 := by
  rw [absTerm_func d x hf (by simp : IsUTermVec ℒₒᵣ 0 (0:V))]
  congr 1
  have hl := absTerms_len d x (by simp : IsUTermVec ℒₒᵣ 0 (0:V))
  exact nth_ext' 0 hl (by simp) (by simp)

private theorem absTerms_pair (d x t u : V) (ht : IsUTerm ℒₒᵣ t) (hu : IsUTerm ℒₒᵣ u) :
    absTerms d x 2 (?[t,u]) = ?[absTerm d x t,absTerm d x u] := by
  have hh : IsUTermVec ℒₒᵣ (2:V) (?[t,u]) := by simp [ht,hu]
  apply nth_ext' (2:V) (absTerms_len d x hh) (by simp [one_add_one_eq_two])
  intro i hi
  rw [absTerms_nth d x hh hi]
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · simp
  · have hh : i+1 < (1:V)+1 := by rwa [one_add_one_eq_two]
    have : i = 0 := by simpa using hh
    subst i
    simp

private theorem instConst (d x w f : V) (hf : (ℒₒᵣ).IsFunc 0 f) :
    termSubst ℒₒᵣ w (absTerm d x (^func 0 f 0)) = ^func 0 f 0 := by
  rw [absTerm_qqConst d x f hf,termSubst_func hf (by simp : IsUTermVec ℒₒᵣ 0 (0:V)), termSubstVec_nil (L:=ℒₒᵣ)]

private theorem instAdd (d x w t u : V) (ht : IsSemiterm ℒₒᵣ d t) (hu : IsSemiterm ℒₒᵣ d u) :
    termSubst ℒₒᵣ w (absTerm d x (qqAdd t u)) =
      qqAdd (termSubst ℒₒᵣ w (absTerm d x t)) (termSubst ℒₒᵣ w (absTerm d x u)) := by
  have ht' := (absTerm_arity x ht).isUTerm
  have hu' := (absTerm_arity x hu).isUTerm
  simp [qqAdd,absTerm_func,absTerms_pair d x t u ht.isUTerm hu.isUTerm,ht.isUTerm,hu.isUTerm,ht',hu']

private theorem instMul (d x w t u : V) (ht : IsSemiterm ℒₒᵣ d t) (hu : IsSemiterm ℒₒᵣ d u) :
    termSubst ℒₒᵣ w (absTerm d x (qqMul t u)) =
      qqMul (termSubst ℒₒᵣ w (absTerm d x t)) (termSubst ℒₒᵣ w (absTerm d x u)) := by
  have ht' := (absTerm_arity x ht).isUTerm
  have hu' := (absTerm_arity x hu).isUTerm
  simp [qqMul,absTerm_func,absTerms_pair d x t u ht.isUTerm hu.isUTerm,ht.isUTerm,hu.isUTerm,ht',hu']

/-- Individual terms already commute with old literal substitution and a
native abstraction/instantiation slot. No closedness of the inserted term
is needed here since terms themselves have no binders. -/
theorem instantiate_encodeTerm (d x r w t : V) (hr : w.[d] = encodeTerm r) :
    termSubst ℒₒᵣ w (absTerm d x (encodeTerm t)) = encodeTerm (Code.replaceTerm x r t) := by
  let P := fun t : V => termSubst ℒₒᵣ w (absTerm d x (encodeTerm t)) = encodeTerm (Code.replaceTerm x r t)
  suffices h : ∀ b : V, ∀ t < b, P t from h (t+1) t (lt_add_one t)
  apply paInd
  · unfold P Code.replaceTerm
    arith_def
  · intro s hs; exact (not_lt_of_ge (zero_le s) hs).elim
  · intro b ih s hs
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hs) with h | he
    · exact ih s h
    subst s
    rcases Code.termCases b with e | ⟨z,e⟩ | ⟨a,e⟩ | ⟨a,c,e⟩ | ⟨a,c,e⟩
    · subst b; simpa [P,nativeZero] using instConst d x w (zeroIndex:V) LOR_func_zeroIndex
    · subst b
      by_cases h : z = x <;> simp [P,h,hr]
    · subst b
      have ha : a < Code.succ a := Code.tag_lt a 2 (by decide)
      have h1 : IsSemiterm ℒₒᵣ d (nativeOne : V) := by simp [nativeOne_eq]
      have hn : termSubst ℒₒᵣ w (absTerm d x nativeOne) = nativeOne :=
        instConst d x w (oneIndex:V) LOR_func_oneIndex
      simp only [P,encode_succ,Code.sub_succ]
      rw [instAdd _ _ _ _ _ (encodeTerm_arity d a) h1,ih _ ha,hn]
    · subst b
      have hh : ⟪a,c⟫ < Code.add a c := Code.tag_lt ⟪a,c⟫ 3 (by decide)
      simp only [P,encode_add,Code.sub_add]
      rw [instAdd _ _ _ _ _ (encodeTerm_arity d a) (encodeTerm_arity d c),
        ih _ ((le_pair_left _ _).trans_lt hh),ih _ ((le_pair_right _ _).trans_lt hh)]
    · subst b
      have hh : ⟪a,c⟫ < Code.mul a c := Code.tag_lt ⟪a,c⟫ 4 (by decide)
      simp only [P,encode_mul,Code.sub_mul]
      rw [instMul _ _ _ _ _ (encodeTerm_arity d a) (encodeTerm_arity d c),
        ih _ ((le_pair_left _ _).trans_lt hh),ih _ ((le_pair_right _ _).trans_lt hh)]

open PropSnd.Definability in
/-- A canonical successor numeral has no free occurrence to abstract at any depth. -/
theorem abstraction_successorNumeral (d x a : V) :
    absTerm d x (successorNumeral a) = successorNumeral a := by
  letI : 𝚺₁-Function₁ (successorNumeral : V → V) := succNum_defined.to_definable
  induction a using paInd
  · arith_def
  case z =>
    rw [successorNumeral_zero,←nativeZero_eq]
    exact absTerm_qqConst d x _ LOR_func_zeroIndex
  case step a ih =>
    have ha := (successorNumeral_closed a).isUTerm
    have h1 : IsUTerm ℒₒᵣ (nativeOne : V) := (by simp [nativeOne_eq] : IsSemiterm ℒₒᵣ 0 (nativeOne:V)).isUTerm
    have h1ab : absTerm d x (nativeOne : V) = nativeOne :=
      absTerm_qqConst d x _ LOR_func_oneIndex
    rw [successorNumeral_succ,←nativeOne_eq]
    simp [qqAdd,ha,h1,absTerms_pair d x _ _ ha h1,ih,h1ab]

end
end PropSnd.NumeralRule.NamedEncode
