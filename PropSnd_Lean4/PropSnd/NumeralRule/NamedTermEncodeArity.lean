import PropSnd.NumeralRule.NamedTermEncode
import PropSnd.Arithmetic.Legality

/-! Arithmetic induction certifies the native arity of the literal term compiler. -/
namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code Program
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

instance encodeTerm_defined : 𝚺₁-Function₁ (encodeTerm : V → V) :=
  (encodeTermProgram.impl.spec).to_definable

theorem encodeTerm_arity (d t : V) : IsSemiterm ℒₒᵣ d (encodeTerm t) := by
  suffices h : ∀ b : V, ∀ t < b, IsSemiterm ℒₒᵣ d (encodeTerm t) from h (t+1) t (lt_add_one t)
  apply paInd
  · definability
  · intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  · intro b ih t ht
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with h | heq
    · exact ih _ h
    subst t
    rcases termCases b with h | ⟨x,h⟩ | ⟨a,h⟩ | ⟨a,c,h⟩ | ⟨a,c,h⟩
    · subst b; rw [encode_zero,nativeZero,IsSemiterm.func (L:=ℒₒᵣ)]; exact ⟨LOR_func_zeroIndex, IsSemitermVec.nil (L:=ℒₒᵣ) d⟩
    · subst b; simp
    · subst b
      have ha : a < succ a := tag_lt a 2 (by decide)
      simp [qqAdd,nativeOne,ih _ ha]
    · subst b
      have hp : ⟪a,c⟫ < add a c := tag_lt ⟪a,c⟫ 3 (by decide)
      simp [qqAdd,ih _ ((le_pair_left _ _).trans_lt hp),ih _ ((le_pair_right _ _).trans_lt hp)]
    · subst b
      have hp : ⟪a,c⟫ < mul a c := tag_lt ⟪a,c⟫ 4 (by decide)
      simp [qqMul,ih _ ((le_pair_left _ _).trans_lt hp),ih _ ((le_pair_right _ _).trans_lt hp)]

end
end PropSnd.NumeralRule.NamedEncode
