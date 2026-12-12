import PropSnd.NumeralRule.NamedFormulaEncodeEquations
import PropSnd.NumeralRule.NativeAbstractionNeg
import PropSnd.Arithmetic.Legality

/-! Exact typing and terminal implication in the Foundation syntax. -/
namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1500000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem encode_signed (p : V) : IsFormula ℒₒᵣ (encodeFormula p) ∧
    IsFormula ℒₒᵣ (encodeComplement p) ∧
    encodeComplement p = neg ℒₒᵣ (encodeFormula p) := by
  let P := fun p : V => IsFormula ℒₒᵣ (encodeFormula p) ∧
    IsFormula ℒₒᵣ (encodeComplement p) ∧ encodeComplement p = neg ℒₒᵣ (encodeFormula p)
  suffices h : ∀ b : V, ∀ p < b, P p from h (p+1) p (lt_add_one p)
  apply paInd
  · unfold P encodeFormula encodeComplement formulaPair
    arith_def
  · intro p hp; exact (not_lt_of_ge (zero_le p) hp).elim
  · intro b ih p hp
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hp) with h | eq
    · exact ih _ h
    subst p
    rcases Code.formulaCases b with ⟨t,u,e⟩ | ⟨p,e⟩ | ⟨p,q,e⟩ | ⟨x,p,e⟩
    · subst b
      have ht := encodeTerm_arity (0:V) t
      have hu := encodeTerm_arity (0:V) u
      have e1 : encodeFormula (Code.eqn t u) = qqEQ (encodeTerm t) (encodeTerm u) := by
        simp [encodeFormula,formulaPair_eqn]
      have e2 : encodeComplement (Code.eqn t u) = qqNEQ (encodeTerm t) (encodeTerm u) := by
        simp [encodeComplement,formulaPair_eqn]
      dsimp only [P]
      rw [e1,e2]
      exact ⟨by simp [IsFormula,qqEQ,ht,hu],by simp [IsFormula,qqNEQ,ht,hu],
        (neg_eq ht.isUTerm hu.isUTerm).symm⟩
    · subst b
      have hb : p < Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
      obtain ⟨hf,hn,he⟩ := ih _ hb
      change IsFormula ℒₒᵣ (encodeFormula (Code.neg p)) ∧
        IsFormula ℒₒᵣ (encodeComplement (Code.neg p)) ∧
        encodeComplement (Code.neg p) = neg ℒₒᵣ (encodeFormula (Code.neg p))
      have e1 : encodeFormula (Code.neg p) = encodeComplement p := by
        simp [encodeFormula,encodeComplement,formulaPair_neg]
      have e2 : encodeComplement (Code.neg p) = encodeFormula p := by
        simp [encodeFormula,encodeComplement,formulaPair_neg]
      rw [e1,e2]
      exact ⟨hn,hf,by rw [he]; simp [hf.isUFormula]⟩
    · subst b
      have hb : ⟪p,q⟫ < Code.and p q := Code.tag_lt ⟪p,q⟫ 2 (by decide)
      obtain ⟨hf,hn,he⟩ := ih _ ((le_pair_left _ _).trans_lt hb)
      obtain ⟨gf,gn,ge⟩ := ih _ ((le_pair_right _ _).trans_lt hb)
      have e1 : encodeFormula (Code.and p q) = qqAnd (encodeFormula p) (encodeFormula q) := by
        simp [encodeFormula,formulaPair_and]
      have e2 : encodeComplement (Code.and p q) = qqOr (encodeComplement p) (encodeComplement q) := by
        simp [encodeComplement,formulaPair_and]
      change IsFormula ℒₒᵣ (encodeFormula (Code.and p q)) ∧
        IsFormula ℒₒᵣ (encodeComplement (Code.and p q)) ∧
        encodeComplement (Code.and p q) = neg ℒₒᵣ (encodeFormula (Code.and p q))
      simp [e1,e2,hf,gf,neg_and hf.isUFormula gf.isUFormula,he,ge]
    · subst b
      have hb : ⟪x,p⟫ < Code.allQ x p := Code.tag_lt ⟪x,p⟫ 3 (by decide)
      obtain ⟨hf,hn,he⟩ := ih _ ((le_pair_right _ _).trans_lt hb)
      have af := abstractFree_arity x hf
      have an := abstractFree_arity x hn
      have e1 : encodeFormula (Code.allQ x p) = qqAll (abstractFree 0 x (encodeFormula p)) := by
        simp [encodeFormula,formulaPair_allQ]
      have e2 : encodeComplement (Code.allQ x p) = qqEx (abstractFree 0 x (encodeComplement p)) := by
        simp [encodeComplement,formulaPair_allQ]
      change IsFormula ℒₒᵣ (encodeFormula (Code.allQ x p)) ∧
        IsFormula ℒₒᵣ (encodeComplement (Code.allQ x p)) ∧
        encodeComplement (Code.allQ x p) = neg ℒₒᵣ (encodeFormula (Code.allQ x p))
      rw [e1,e2]
      exact ⟨by simpa using af,by simpa using an,by rw [he,abstractFree_neg x hf,neg_all af.isUFormula]⟩

theorem encode_native_terminal (x m w : V) :
    encodeFormula (Code.imp (Code.allQ x m) w) = terminalImp x (encodeFormula m) (encodeFormula w) := by
  rw [encode_imp,(encode_signed _).2.2]
  simp [terminalImp,bindAll,encodeFormula,formulaPair_allQ]

end
end PropSnd.NumeralRule.NamedEncode
