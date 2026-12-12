import PropSnd.NumeralRule.NativeOpenRankMonoPR
import PropSnd.NumeralRule.PositiveHistoryD2OpenZero
import PropSnd.NumeralRule.NativeVectorSubstitution
import PropSnd.NumeralRule.NativeLiteralPairProof
import PropSnd.NumeralRule.NativeRankOneTransport

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeFixedNormalize PositiveHistory WitnessVectorBase
  NativeOpenRankMono NativeVectorSubstitution
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
private abbrev FF (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
private abbrev JA := normalFormula vectorAndGraph
private abbrev SQ := normalFormula PropSnd.Arithmetic.sentenceDef
private def j3 : Semisentence ℒₒᵣ 3 := “p q r. !JA r p q”
private def s0 : Semisentence ℒₒᵣ 3 := “p q r. !SQ p”
private def s1 : Semisentence ℒₒᵣ 3 := “p q r. !SQ q”
private def constQ {n} (f : Semisentence ℒₒᵣ n) : Program := .constant (⌜f⌝ : ℕ)
private theorem constQ_eval {n} (f : Semisentence ℒₒᵣ n) (x : V) :
    (constQ f).eval x = (⌜f⌝ : FF V n).val := by
  simpa only [constQ,Program.eval_constant] using
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) f)

private def impQ (p q : Program) : Program :=
  .plus (.pair (.constant 5) (.pair (.call nativeNegProgram p) q)) .one
private theorem impQ_eval (p q : Program) (x : V) (h : IsUFormula ℒₒᵣ (p.eval x)) :
    (impQ p q).eval x = imp ℒₒᵣ (p.eval x) (q.eval x) := by
  have hn : nativeNegProgram.eval (p.eval x) = neg ℒₒᵣ (p.eval x) := nativeNegCode_exact h
  simp [impQ,imp,qqOr,hn]
open private adj from PropSnd.NumeralRule.NativeLiteralPairProof
open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport
private def rankCellP (k : ℕ) : Program := .call vectorSubstP
  (.pair (adj (.plus (.pair .zero (.constant k)) .one) .zero) (rankMatrixP vectorNamedProvability))
private theorem rankCellP_eval (k : Fin 3) (i K : V) :
    (rankCellP k.val).eval ⟪i,K⟫ =
      ((rankMatrix vectorNamedProvability i K).subst ![#'k]).val := by
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 1 3 := ![#'k]
  have e : (⟪0,(k.val : V)⟫ + 1) ∷ (0:V) = w.val := by rfl
  have eq : (adj (.plus (.pair .zero (.constant k.val)) .one) .zero).eval (⟪i,K⟫ : V) = w.val := by
    simpa [adj,←adjoin_def] using e
  change (Program.call vectorSubstP
    (.pair (adj (.plus (.pair .zero (.constant k.val)) .one) .zero)
      (rankMatrixP vectorNamedProvability))).eval ⟪i,K⟫ = _
  simp only [Program.eval_call,Program.eval_pair,eq]
  change vectorSubstOut w.val ((rankMatrixP vectorNamedProvability).eval ⟪i,K⟫) = _
  rw [rankMatrixP_eval,vectorSubstOut_exact w.isSemitermVec
    (rankMatrix vectorNamedProvability i K).isSemiformula.isUFormula]
  rfl

private def openRankAndBodyP : Program :=
  impQ (constQ j3) (impQ (constQ s0) (impQ (constQ s1)
    (impQ (rankCellP 0) (impQ (rankCellP 1) (rankCellP 2)))))

private theorem j3_exact : (⌜j3⌝ : FF V 3) =
    ((⌜JA⌝ : FF V 3).subst ![#'2,#'0,#'1]) := by
  simp [j3,quoteSubst]
  congr 1
  funext i; fin_cases i <;> rfl
private theorem s0_exact : (⌜s0⌝ : FF V 3) = ((⌜SQ⌝ : FF V 1).subst ![#'0]) := by
  simp [s0,quoteSubst]
  congr 1
  funext i; fin_cases i; rfl
private theorem s1_exact : (⌜s1⌝ : FF V 3) = ((⌜SQ⌝ : FF V 1).subst ![#'1]) := by
  simp [s1,quoteSubst]
  congr 1
  funext i; fin_cases i; rfl

private theorem openRankAndBodyP_exact (i K : V) :
    openRankAndBodyP.eval ⟪i,K⟫ = (openRankAndBody i K).val := by
  let A := rankMatrix vectorNamedProvability i K
  let w := (⟪i,K⟫ : V)
  have hJ : IsUFormula ℒₒᵣ ((constQ j3).eval w) := by rw [constQ_eval]; exact (⌜j3⌝ : FF V 3).isSemiformula.isUFormula
  have hS0 : IsUFormula ℒₒᵣ ((constQ s0).eval w) := by rw [constQ_eval]; exact (⌜s0⌝ : FF V 3).isSemiformula.isUFormula
  have hS1 : IsUFormula ℒₒᵣ ((constQ s1).eval w) := by rw [constQ_eval]; exact (⌜s1⌝ : FF V 3).isSemiformula.isUFormula
  have e0 : (rankCellP 0).eval w = (A.subst ![#'0]).val := rankCellP_eval (0:Fin 3) i K
  have e1 : (rankCellP 1).eval w = (A.subst ![#'1]).val := rankCellP_eval (1:Fin 3) i K
  have e2 : (rankCellP 2).eval w = (A.subst ![#'2]).val := rankCellP_eval (2:Fin 3) i K
  have hA0 : IsUFormula ℒₒᵣ ((rankCellP 0).eval w) := by
    rw [e0]
    exact (A.subst ![#'0]).isSemiformula.isUFormula
  have hA1 : IsUFormula ℒₒᵣ ((rankCellP 1).eval w) := by
    rw [e1]
    exact (A.subst ![#'1]).isSemiformula.isUFormula
  change openRankAndBodyP.eval w = _
  unfold openRankAndBodyP
  rw [impQ_eval _ _ _ hJ,impQ_eval _ _ _ hS0,impQ_eval _ _ _ hS1,
    impQ_eval _ _ _ hA0,impQ_eval _ _ _ hA1]
  rw [constQ_eval,constQ_eval,constQ_eval,j3_exact,s0_exact,s1_exact,
    e0,e1,e2]
  rfl

private def allP (p : Program) : Program := .plus (.pair (.constant 6) p) .one

/-- Exact formula, whose code is the inductive statement's proof target. -/
def openRankAndCodeP : Program := allP (allP (allP openRankAndBodyP))

theorem openRankAndCodeP_exact (i K : V) :
    openRankAndCodeP.eval ⟪i,K⟫ = (openRankAnd i K).val := by
  simp [openRankAndCodeP,allP,openRankAndBodyP_exact,openRankAnd,qqAll]

end
end PropSnd.NumeralRule.NativeJointTerminal
