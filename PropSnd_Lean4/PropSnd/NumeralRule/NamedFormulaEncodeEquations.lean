import PropSnd.NumeralRule.NamedFormulaEncode

namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem formulaPair_eqn (t u : V) :
    formulaPair (Code.eqn t u) = ⟪qqEQ (encodeTerm t) (encodeTerm u), qqNEQ (encodeTerm t) (encodeTerm u)⟫ := by
  simp [formulaPair,row,Code.eqn]

theorem formulaPair_neg (p : V) :
    formulaPair (Code.neg p) = ⟪encodeComplement p,encodeFormula p⟫ := by
  have hp : p < Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
  have hd : Code.neg p / 4 = p := by simpa [Code.neg] using Code.tag_div p 1 (by decide)
  have hm : Code.neg p % 4 = 1 := by simp [Code.neg]
  simp [formulaPair,row,hd,hm,table_nth hp,encodeComplement,encodeFormula,
    show (1:V) ≠ 0 by exact_mod_cast (by decide : (1:Nat) ≠ 0)]

theorem formulaPair_and (p q : V) :
    formulaPair (Code.and p q) =
      ⟪qqAnd (encodeFormula p) (encodeFormula q),qqOr (encodeComplement p) (encodeComplement q)⟫ := by
  have hb : ⟪p,q⟫ < Code.and p q := Code.tag_lt ⟪p,q⟫ 2 (by decide)
  have hd : Code.and p q / 4 = ⟪p,q⟫ := Code.tag_div ⟪p,q⟫ 2 (by decide)
  have hm : Code.and p q % 4 = 2 := Code.tag_mod ⟪p,q⟫ 2 (by decide)
  have hp : p < Code.and p q := (le_pair_left _ _).trans_lt hb
  have hq : q < Code.and p q := (le_pair_right _ _).trans_lt hb
  simp [formulaPair,row,hd,hm,table_nth hp,table_nth hq,encodeComplement,encodeFormula,
    show (2:V) ≠ 0 by exact_mod_cast (by decide : (2:Nat) ≠ 0),
    show (2:V) ≠ 1 by exact_mod_cast (by decide : (2:Nat) ≠ 1)]

theorem formulaPair_allQ (x p : V) :
    formulaPair (Code.allQ x p) =
      ⟪qqAll (abstractFree 0 x (encodeFormula p)),qqEx (abstractFree 0 x (encodeComplement p))⟫ := by
  have hb : ⟪x,p⟫ < Code.allQ x p := Code.tag_lt ⟪x,p⟫ 3 (by decide)
  have hd : Code.allQ x p / 4 = ⟪x,p⟫ := Code.tag_div ⟪x,p⟫ 3 (by decide)
  have hm : Code.allQ x p % 4 = 3 := Code.tag_mod ⟪x,p⟫ 3 (by decide)
  have hp : p < Code.allQ x p := (le_pair_right _ _).trans_lt hb
  simp [formulaPair,row,hd,hm,table_nth hp,encodeComplement,encodeFormula,
    show (3:V) ≠ 0 by exact_mod_cast (by decide : (3:Nat) ≠ 0),
    show (3:V) ≠ 1 by exact_mod_cast (by decide : (3:Nat) ≠ 1)]

/-- The old implication is translated to a literal NNF disjunction. -/
theorem encode_imp (a w : V) :
    encodeFormula (Code.imp a w) = qqOr (encodeComplement a) (encodeFormula w) := by
  change encodeFormula (Code.neg (Code.and a (Code.neg w))) = _
  simp only [encodeFormula,formulaPair_neg,pi₁_pair,encodeComplement,formulaPair_and,pi₂_pair]

theorem encode_terminal (x m w : V) :
    encodeFormula (Code.imp (Code.allQ x m) w) =
      qqOr (qqEx (abstractFree 0 x (encodeComplement m))) (encodeFormula w) := by
  rw [encode_imp]
  simp [encodeComplement,formulaPair_allQ]

end
end PropSnd.NumeralRule.NamedEncode
