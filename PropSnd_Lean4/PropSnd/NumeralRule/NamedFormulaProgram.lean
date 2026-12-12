import PropSnd.NumeralRule.NativeAbsFormulaProgram
import PropSnd.NumeralRule.NativeLowStep

namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic Program NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def codeRow : Program :=
  let s := .quot k (.constant 4)
  let t := .modulo k (.constant 4)
  let l := .fst s
  let r := .snd s
  let a := .entry acc l
  let b := .entry acc r
  let z := .entry acc s
  let mk := fun n p => Program.plus (.pair (.constant n) p) .one
  let terms := .snoc (.snoc .zero (.call encodeTermProgram l)) (.call encodeTermProgram r)
  let args := .pair (.constant 2) (.pair (.constant eqIndex) terms)
  let abstract := fun q => .call abstractFreeP (.pair .zero (.pair l q))
  .condEq t .zero (.pair (mk 0 args) (mk 1 args))
    (.condEq t .one (.pair (.snd z) (.fst z))
      (.condEq t (.constant 2)
        (.pair (mk 4 (.pair (.fst a) (.fst b))) (mk 5 (.pair (.snd a) (.snd b))))
        (.pair (mk 6 (abstract (.fst b))) (mk 7 (abstract (.snd b))))))

def formulaPairP : Program := byCode codeRow .arg .zero

def encodeFormulaP : Program := .fst formulaPairP

def pairOut (p : V) : V := formulaPairP.eval p

theorem encodeFormulaP_primrec : Primrec (Native.run encodeFormulaP) := Native.run_primrec _

private theorem pairOut_row (p : V) :
    pairOut p = codeRow.eval ⟪p,⟪tab codeRow p (0:V),0⟫⟫ := by
  unfold pairOut formulaPairP
  rw [eval_below]
  simp

private theorem old_history (p i : V) (h : i<p) :
    nth (tab codeRow p (0:V)) i = pairOut i := by
  rw [tab_entry _ _ _ _ h,pairOut_row]

theorem pairOut_exact (p : V) : pairOut p = formulaPair p := by
  suffices H : ∀ n : V, ∀ p<n, pairOut p = formulaPair p from H (p+1) p (lt_add_one p)
  apply paInd
  · unfold pairOut formulaPair
    arith_def
  · intro p h; exact (not_lt_of_ge (zero_le p) h).elim
  · intro n ih p h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp h) with hl | rfl
    · exact ih _ hl
    rcases Code.formulaCases p with ⟨t,u,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨x,p,rfl⟩
    · rw [pairOut_row,formulaPair_eqn]
      generalize tab codeRow (Code.eqn t u) (0:V) = H
      simp [codeRow,qqEQ,qqNEQ,qqRel,qqNRel,Program.k,Code.eqn,encodeTerm]
    · have hp : p<Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
      have e := (old_history _ p hp).trans (ih _ hp)
      have hd : Code.neg p / 4=p := by simpa [Code.neg] using Code.tag_div p 1 (by decide)
      have hm : Code.neg p % 4=1 := by simp [Code.neg]
      rw [pairOut_row,formulaPair_neg]
      generalize tab codeRow (Code.neg p) (0:V) = H at e ⊢
      simp [codeRow,Program.k,Program.acc,hd,hm,e,encodeComplement,encodeFormula,
        show (1:V)≠0 by exact_mod_cast (by decide : (1:ℕ)≠0)]
    · have hb : ⟪p,q⟫ < Code.and p q := Code.tag_lt ⟪p,q⟫ 2 (by decide)
      have hp := (le_pair_left _ _).trans_lt hb
      have hq := (le_pair_right _ _).trans_lt hb
      have ep := (old_history _ p hp).trans (ih _ hp)
      have eq := (old_history _ q hq).trans (ih _ hq)
      have hd : Code.and p q / 4 = ⟪p,q⟫ := Code.tag_div _ 2 (by decide)
      have hm : Code.and p q % 4 = 2 := Code.tag_mod _ 2 (by decide)
      rw [pairOut_row,formulaPair_and]
      generalize tab codeRow (Code.and p q) (0:V) = H at ep eq ⊢
      simp [codeRow,Program.k,Program.acc,hd,hm,ep,eq,encodeComplement,encodeFormula,qqAnd,qqOr,
        show (2:V)≠0 by exact_mod_cast (by decide : (2:ℕ)≠0),
        show (2:V)≠1 by exact_mod_cast (by decide : (2:ℕ)≠1)]
    · have hb : ⟪x,p⟫ < Code.allQ x p := Code.tag_lt ⟪x,p⟫ 3 (by decide)
      have hp := (le_pair_right _ _).trans_lt hb
      have ep := (old_history _ p hp).trans (ih _ hp)
      have hd : Code.allQ x p / 4 = ⟪x,p⟫ := Code.tag_div _ 3 (by decide)
      have hm : Code.allQ x p % 4 = 3 := Code.tag_mod _ 3 (by decide)
      rw [pairOut_row,formulaPair_allQ]
      generalize tab codeRow (Code.allQ x p) (0:V) = H at ep ⊢
      simp [codeRow,Program.k,Program.acc,hd,hm,ep,encodeComplement,encodeFormula,qqAll,qqEx,
        show (3:V)≠0 by exact_mod_cast (by decide : (3:ℕ)≠0),
        show (3:V)≠1 by exact_mod_cast (by decide : (3:ℕ)≠1)]
      exact ⟨formulaOut_exact 0 x (encodeFormula p) (encode_signed p).1.isUFormula,
        formulaOut_exact 0 x (encodeComplement p) (encode_signed p).2.1.isUFormula⟩

theorem encodeFormulaP_exact (p : V) : encodeFormulaP.eval p = encodeFormula p := by
  change π₁ (pairOut p) = π₁ (formulaPair p)
  rw [pairOut_exact]

end
end PropSnd.NumeralRule.NamedEncode

namespace PropSnd.NumeralRule.NativeLow
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NamedEncode
open scoped LO.FirstOrder.Arithmetic

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

def certifiedLowP (base : Semisentence ℒₒᵣ 2) : Program := lowProofP encodeFormulaP base

theorem certifiedLowP_primrec (base : Semisentence ℒₒᵣ 2) :
    Primrec (Native.run (certifiedLowP base)) := Native.run_primrec _

theorem certifiedLowP_code {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (base : Semisentence ℒₒᵣ 2) (j k w : V) :
    (𝗣𝗔 : ArithmeticTheory).Proof ((certifiedLowP base).eval ⟪j,⟪k,w⟫⟫)
      (encodeFormula ((Internal.lowProgram base).eval ⟪j,⟪k,w⟫⟫)) :=
  lowProofP_code encodeFormulaP base encodeFormulaP_exact j k w

noncomputable def verifiesCertifiedLow (base : Semisentence ℒₒᵣ 2) : Sentence ℒₒᵣ :=
  “∀ j k w, ∃ d f u t, !pairDef u k w ∧ !pairDef t j u ∧
    !((certifiedLowP base).graph) d t ∧ !(lowTargetGraph base) f j k w ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

theorem paVerifiesCertifiedLow (base : Semisentence ℒₒᵣ 2) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesCertifiedLow base := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simpa [verifiesCertifiedLow,models_iff,lowTargetGraph_spec,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff]
    using certifiedLowP_code (V:=M) base

end PropSnd.NumeralRule.NativeLow
