import PropSnd.NumeralRule.NativeOpaqueCollapsePR
import PropSnd.NumeralRule.NativeAbsFormulaProgram
import PropSnd.NumeralRule.NamedFormulaProgram
import PropSnd.NumeralRule.PositiveHistoryOpenFreshProof

namespace PropSnd.NumeralRule.NativeLobOpaqueDiagonal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Definability
open NativeFixedNormalize NativeAbstraction NamedEncode NativeOpaqueCollapse FinitePAProof
open NativeOpaqueCircuit (F)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open private openCode encode_imp_eq from PropSnd.NumeralRule.NativeLobDiagonalProof
open private encode_and from PropSnd.NumeralRule.NativeFixedFormulaQuote
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof

private def oldGuardP (g b : Program) : Program :=
  .exQ .one (.conj (.eqn (.varTerm .one) (.num g))
    (.exQ (.constant 2) (.conj (.eqn (.varTerm (.constant 2)) (.num b)) g)))

private theorem oldGuardP_exact (g b : Program) (x : V) :
    (oldGuardP g b).eval x = opaqueGuard (g.eval x) (b.eval x) := by
  simp [oldGuardP,opaqueGuard,Nat.cast_ofNat]

private def openCodeP (p : Program) : Program :=
  .call abstractFreeP (.pair .zero (.pair .zero (.call encodeFormulaP p)))

private theorem openCodeP_exact (p : Program) (x : V) :
    (openCodeP p).eval x = (openCode (p.eval x)).val := by
  simp only [openCodeP,Program.eval_call,Program.eval_pair,Program.eval_zero,encodeFormulaP_exact]
  change formulaOut 0 0 (encodeFormula (p.eval x)) = _
  rw [formulaOut_exact 0 0 _ (encode_signed (p.eval x)).1.isUFormula]
  rfl

private theorem graphSwapped_shift : (graphSwapped (V:=V)).shift = graphSwapped := by
  simp [graphSwapped,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]

theorem literalGuard_shift (g b : V) : (literalGuardF g b).shift = literalGuardF g b := by
  have h (x : V) : (SNum x).shift = SNum x := by
    apply Bootstrapping.Semiterm.ext
    simp [SNum]
  simp [literalGuardF,graphSwapped_shift,h,
    ←Bootstrapping.Semiterm.bShift_shift_comm]

def diagonalProofP (base : Semisentence ℒₒᵣ 2) : Program :=
  let B := Internal.templateProgram base
  let D := opaqueDiagP base
  let G := openCodeP (oldGuardP opaqueGuardP B)
  let A := openCodeP (.neg B)
  let t := .call encodeTermProgram (.num D)
  let v := .pair opaqueGuardP B
  .call collapseP (.pair G (.pair A (.pair t
    (.pair (.call guardHitProofP v) (.call functionalProofP v)))))

private def oldAtP (base : Semisentence ℒₒᵣ 2) : Program :=
  .call (Internal.atProgram base) (.pair (.fst .arg) (.pair (.snd .arg) (opaqueDiagP base)))

private def oldIff (p q : Program) : Program := .conj (.imp p q) (.imp q p)

def diagonalTargetP (base : Semisentence ℒₒᵣ 2) : Program :=
  .call encodeFormulaP (oldIff (opaqueDiagP base) (.neg (oldAtP base)))

theorem diagonalProofP_primrec (base : Semisentence ℒₒᵣ 2) :
    Primrec (Native.run (diagonalProofP base)) := Native.run_primrec _

theorem diagonalTargetP_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (diagonalTargetP base).eval ⟪i,K⟫ = encodeFormula (iffCode (opaqueDiag base i K)
      (Code.neg (Internal.atCode base i K (opaqueDiag base i K)))) := by
  simp [diagonalTargetP,oldIff,oldAtP,encodeFormulaP_exact,opaqueDiagP_exact,
    Code.conn,Sequent.Connectives.iff]
  rfl

attribute [local irreducible] collapseP guardHitProofP functionalProofP opaqueDiagP opaqueGuardP

theorem diagonalProofP_checked (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (𝗣𝗔 : ArithmeticTheory).Proof ((diagonalProofP base).eval ⟪i,K⟫)
      ((diagonalTargetP base).eval ⟪i,K⟫) := by
  let u : V := ⟪i,K⟫
  let b := Internal.template base i K
  let g : V := opaqueGuardCode
  let d := opaqueDiag base i K
  let G := literalGuardF g b
  let A := openCode (Code.neg b)
  let t := SNum d
  have eD : d = opaqueWrap g b := rfl
  have ht : t.shift = t := by
    apply Bootstrapping.Semiterm.ext
    simp [t,SNum]
  have hb : t.bShift.val = t.val := successorNumeral_termBShift d
  have hit := guardHitStateP_checked g b
  have func := functionalStateP_checked g b
  dsimp only at hit func
  have eHit : Proof 0 (guardHitProofP.eval ⟪g,b⟫) (G.subst ![t]).val := by
    dsimp only [t]
    rw [guardHitProofP,Program.eval_fst,eD,←hit.2]
    exact hit.1
  have eFunc : Proof 0 (functionalProofP.eval ⟪g,b⟫)
      (∀' (G ⭤ (t.bShift ≐ Bootstrapping.Semiterm.bvar 0))).val := by
    rw [functionalProofP,Program.eval_fst]
    have H := func.2 ▸ func.1
    simpa [guardFunctionalF,G,t,eD] using H
  have PR := collapseP_checked G A t (guardHitProofP.eval ⟪g,b⟫) (functionalProofP.eval ⟪g,b⟫)
    (literalGuard_shift g b) ht hb eHit eFunc
  have eTemplate : (Internal.templateProgram base).eval u = b := rfl
  have eDiag : (opaqueDiagP base).eval u = d := opaqueDiagP_exact base i K
  have eG : (openCodeP (oldGuardP opaqueGuardP (Internal.templateProgram base))).eval u = G.val := by
    rw [openCodeP_exact,oldGuardP_exact,eTemplate,opaqueGuardP_exact,literalGuard_exact]
  have eA : (openCodeP (.neg (Internal.templateProgram base))).eval u = A.val := by
    rw [openCodeP_exact,Code.interp_neg,eTemplate]
  have eT : (Program.call encodeTermProgram (.num (opaqueDiagP base))).eval u = t.val := by
    rw [Program.eval_call]
    have E : (Program.num (opaqueDiagP base)).eval u = Code.num d := by
      change Code.num ((opaqueDiagP base).eval u) = _
      rw [eDiag]
    rw [E]
    exact encode_numeral d
  have e₁ : (∀' (G ➝ A)).val = encodeFormula d := opaqueDiag_native_exact base i K
  have e₂ : (A.subst ![t]).val = encodeFormula (Code.neg (Internal.atCode base i K d)) :=
    opaquePayload_native_exact base i K d
  have codeP : (diagonalProofP base).eval u = collapseP.eval
      ⟪G.val,A.val,t.val,guardHitProofP.eval ⟪g,b⟫,functionalProofP.eval ⟪g,b⟫⟫ := by
    simp only [diagonalProofP,Program.eval_call,Program.eval_pair,eG,eA,eT,opaqueGuardP_exact,eTemplate]
    dsimp only [g]
  show (𝗣𝗔 : ArithmeticTheory).Proof ((diagonalProofP base).eval u) ((diagonalTargetP base).eval ⟪i,K⟫)
  rw [diagonalTargetP_exact,codeP,←proof_empty]
  change Proof 0 _ (encodeFormula (Code.and (imp d (Code.neg (Internal.atCode base i K d)))
    (imp (Code.neg (Internal.atCode base i K d)) d)))
  rw [encode_and,encode_imp_eq,encode_imp_eq]
  rw [e₁,e₂] at PR
  exact PR

def diagonalVerification (base : Semisentence ℒₒᵣ 2) : Sentence ℒₒᵣ :=
  “∀ x, ∃ d f, !((diagonalProofP base).graph) d x ∧ !((diagonalTargetP base).graph) f x ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] diagonalProofP diagonalTargetP
theorem paVerifiesOpaqueDiagonal (base : Semisentence ℒₒᵣ 2) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ diagonalVerification base := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have h (x : M) :
      (𝗣𝗔 : ArithmeticTheory).Proof ((diagonalProofP base).eval x) ((diagonalTargetP base).eval x) := by
    rw [←pair_unpair x]
    exact diagonalProofP_checked base _ _
  simpa [diagonalVerification,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using h

end
end PropSnd.NumeralRule.NativeLobOpaqueDiagonal
