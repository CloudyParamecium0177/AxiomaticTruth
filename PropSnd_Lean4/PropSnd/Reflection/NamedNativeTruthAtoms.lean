import PropSnd.NumeralRule.NamedNativeTerminal
import PropSnd.NumeralRule.NamedEncodeNumerals
import PropSnd.Reflection.FoundationExactAtoms
import PropSnd.Reflection.FoundationTruthChart

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.NumeralRule.NamedEncode
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Definability.CanonicalTermValue
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1000000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The native decoder preserves the value of every internal old term,
under an assignment that identifies native odd names with old names
on the odd-name namespace. -/
theorem named_native_term_truth {w e f : V}
    (h : ∀ x, lookupE f (x*2+1) = lookupE e x) (t : V) :
    tvalE f (foundationEnvTerm w (encodeTerm t)) = tvalE e t := by
  suffices hh : ∀ z : V, ∀ p < z,
      tvalE f (foundationEnvTerm w (encodeTerm p)) = tvalE e p from hh (t+1) t (lt_add_one t)
  apply paInd
  · arith_def
  · intro t ht
    exact (not_lt_of_ge (zero_le t) ht).elim
  · intro z ih p hp
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hp) with he | he
    · exact ih _ he
    subst p
    rcases termCases z with h0 | ⟨x,hx⟩ | ⟨p,hp⟩ | ⟨p,q,hpq⟩ | ⟨p,q,hpq⟩
    · subst z
      rw [encode_zero,nativeZero,foundationEnvTerm_arity LOR_func_zeroIndex (by simp),coe_zeroIndex_eq]
      simp
    · subst z
      rw [encode_variableTerm,foundationEnvTerm_fvar,tvalE_var,tvalE_var,h]
    · subst z
      have hh : p < Code.succ p := tag_lt p 2 (by decide)
      have hs := (encodeTerm_arity (0:V) p).isUTerm
      have hone : IsUTerm ℒₒᵣ (nativeOne : V) := by
        unfold nativeOne
        exact IsUTerm.func (L:=ℒₒᵣ) LOR_func_oneIndex (by simp)
      rw [encode_succ,qqAdd,foundationEnvTerm_arity LOR_func_addIndex (by simp [hs,hone]),
        coe_addIndex_eq]
      simp
      rw [nativeOne,foundationEnvTerm_arity LOR_func_oneIndex (by simp),coe_oneIndex_eq]
      have h2 : tvalE f (2 : V) = 1 := by
        simpa [Code.succ] using (tvalE_succ f (0 : V)).trans (by simp)
      simp [h2,ih _ hh]
    · subst z
      have ht : ⟪p,q⟫ < Code.add p q := tag_lt _ 3 (by decide)
      have hp := (encodeTerm_arity (0:V) p).isUTerm
      have hq := (encodeTerm_arity (0:V) q).isUTerm
      rw [encode_add,qqAdd,foundationEnvTerm_arity LOR_func_addIndex (by simp [hp,hq]),
        coe_addIndex_eq]
      simp [ih _ ((le_pair_left _ _).trans_lt ht),ih _ ((le_pair_right _ _).trans_lt ht)]
    · subst z
      have ht : ⟪p,q⟫ < Code.mul p q := tag_lt _ 4 (by decide)
      have hp := (encodeTerm_arity (0:V) p).isUTerm
      have hq := (encodeTerm_arity (0:V) q).isUTerm
      rw [encode_mul,qqMul,foundationEnvTerm_arity LOR_func_mulIndex (by simp [hp,hq]),
        coe_mulIndex_eq]
      simp [ih _ ((le_pair_left _ _).trans_lt ht),ih _ ((le_pair_right _ _).trans_lt ht)]

theorem named_native_eqn {D : V → V → Prop} (cs : CSClauses D)
    {w e f : V} (h : ∀ x, lookupE f (x*2+1) = lookupE e x) (a b : V) :
    Dx D (foundationEnvFormula w (encodeFormula (Code.eqn a b))) f ↔
      Dx D (Code.eqn a b) e := by
  have ht := (encodeTerm_arity (0:V) a).isUTerm
  have hu := (encodeTerm_arity (0:V) b).isUTerm
  rw [show encodeFormula (Code.eqn a b) = qqEQ (encodeTerm a) (encodeTerm b) by
    simp [encodeFormula,formulaPair_eqn]]
  unfold qqEQ
  rw [foundationEnvFormula_rel _ LOR_rel_eqIndex (by simp [ht,hu])]
  simp [show (eqIndex : V) = 0 by rfl, Dx_eqn cs,named_native_term_truth h]

theorem named_native_neq {D : V → V → Prop} (cs : CSClauses D)
    {w e f : V} (h : ∀ x, lookupE f (x*2+1) = lookupE e x) (a b : V) :
    Dx D (foundationEnvFormula w (encodeComplement (Code.eqn a b))) f ↔
      ¬ Dx D (Code.eqn a b) e := by
  have ht := (encodeTerm_arity (0:V) a).isUTerm
  have hu := (encodeTerm_arity (0:V) b).isUTerm
  rw [show encodeComplement (Code.eqn a b) = qqNEQ (encodeTerm a) (encodeTerm b) by
    simp [encodeComplement,formulaPair_eqn]]
  unfold qqNEQ
  rw [foundationEnvFormula_nrel _ LOR_rel_eqIndex (by simp [ht,hu])]
  simp [show (eqIndex : V) = 0 by rfl,Dx_neg cs,Dx_eqn cs,named_native_term_truth h]


end PropSnd.Reflection
