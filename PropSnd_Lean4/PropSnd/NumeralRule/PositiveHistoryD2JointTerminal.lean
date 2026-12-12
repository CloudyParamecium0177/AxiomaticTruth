import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.PositiveHistoryD2LookupLogic
import PropSnd.NumeralRule.PositiveHistoryD3NativeQuote

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Definability
open WitnessVectorBase NamedEncode NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (d : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ d
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

private abbrev AGraph := normalFormula vectorAndGraph
private abbrev XTerminal := normalFormula (Internal.terminal vectorNamedProvability)
private abbrev MatrixGuard := normalFormula matrixTest

private def jointTerminalBody : Semisentence ℒₒᵣ 6 :=
  “n m r q p K. !AGraph r p q → !XTerminal K p m → !XTerminal K q n →
    ∃ s, !AGraph s m n ∧ !MatrixGuard m ∧ !MatrixGuard n ∧ !XTerminal K r s”

open private all_matrix_only from PropSnd.NumeralRule.WitnessVectorDeduction in
open private eval_terminal from PropSnd.NumeralRule.Interpretation in
private theorem pa_jointTerminalBody : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' ∀' jointTerminalBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' ∀' ∀' jointTerminalBody)
  simp [jointTerminalBody,normalFormula_eval]
  intro K p q r m n hr hp hq
  have vm {k : ℕ} (v : Fin k → M) (a b c : Fin k) :
      (fun i => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
        (![ (#a : ClosedSemiterm ℒₒᵣ k),#b,#c] i)) = ![v a,v b,v c] := by
    funext i; fin_cases i <;> rfl
  rw [vm,vectorAndGraph_read] at hr
  change r = Code.and p q at hr
  subst r
  rw [vm,eval_terminal] at hp hq
  change Sent p ∧ Sent (allQ 0 m) ∧ VBase K (Code.imp (allQ 0 m) p) at hp
  change Sent q ∧ Sent (allQ 0 n) ∧ VBase K (Code.imp (allQ 0 n) q) at hq
  refine ⟨Code.and m n,?_,?_,?_,?_⟩
  · rw [vm,vectorAndGraph_read]; rfl
  · exact hp.2.1
  · exact hq.2.1
  · rw [vm,eval_terminal]
    have hS : Sent (allQ 0 (Code.and m n)) := by
      apply sent_all
      intro x t hx
      rw [sub_and,all_matrix_only hp.2.1 x t hx,all_matrix_only hq.2.1 x t hx]
    exact ⟨sentAnd _ _ hp.1 hq.1,hS,vector_base_terminal_join hS hp.2.2 hq.2.2⟩

def openJointTerminalBody (K r m n : Tm V) : F V 1 :=
  let J : F V 3 := ⌜AGraph⌝
  let M : F V 1 := ⌜MatrixGuard⌝
  let T : F V 3 := ⌜XTerminal⌝
  J.subst ![#'0,m.bShift,n.bShift] ⋏ M.subst ![m.bShift] ⋏ M.subst ![n.bShift] ⋏
    T.subst ![K.bShift,r.bShift,#'0]

def openJointTerminal (K r m n : Tm V) : F V 0 := ∃' openJointTerminalBody K r m n

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
set_option maxHeartbeats 2000000 in
theorem native_jointTerminal_quote (K p q r m n : Tm V) :
    𝓣open ⊢ openVectorAndGraph r p q ➝ openTerminalAt K p m ➝ openTerminalAt K q n ➝
      openJointTerminal K r m n := by
  let B : F V 6 := ⌜jointTerminalBody⌝
  have h : 𝓣open ⊢ ∀' ∀' ∀' ∀' ∀' ∀' B := by
    have hh : 𝓣open ⊢ (⌜∀' ∀' ∀' ∀' ∀' ∀' jointTerminalBody⌝ : F V 0) :=
      (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
        ⟨⌜pa_jointTerminalBody.get⌝,proof_of_quote_proof _⟩
    simpa [B] using hh
  have H4 := TProof.specialize₄! h r q p K
  have H2 : 𝓣open ⊢ ∀' ∀' (B.subst ![#'0,#'1,r.bShift.bShift,q.bShift.bShift,p.bShift.bShift,
      K.bShift.bShift]) := by simpa [Bootstrapping.SemitermVec.q] using H4
  have H' := TProof.specialize₂! H2 n m
  let W : Bootstrapping.SemitermVec V ℒₒᵣ 6 0 := ![n,m,r,q,p,K]
  have H : 𝓣open ⊢ B.subst W := by
    simp [Bootstrapping.Semiformula.substs_substs] at H'
    have e (x : Tm V) :
        x.bShift.bShift.subst (![n,m] : Bootstrapping.SemitermVec V ℒₒᵣ 2 0) = x := by
      rw [Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ)]
      simp
    simpa [W,e] using H'
  have eJ : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 6), #4,#3] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![r,p,q] := by
    funext j; fin_cases j <;> simp [W]
  have eTp : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#5 : ClosedSemiterm ℒₒᵣ 6), #4,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![K,p,m] := by
    funext j; fin_cases j <;> simp [W]
  have eTq : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#5 : ClosedSemiterm ℒₒᵣ 6), #3,#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![K,q,n] := by
    funext j; fin_cases j <;> simp [W]
  have eO : ((Bootstrapping.Semiterm.subst W.q)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 7), #2,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 7)) = ![#'0,m.bShift,n.bShift] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eM : ((Bootstrapping.Semiterm.subst W.q)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 7)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 7)) = ![m.bShift] := by
    funext j; fin_cases j; simp [W,Bootstrapping.SemitermVec.q]
  have eN : ((Bootstrapping.Semiterm.subst W.q)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 7)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 7)) = ![n.bShift] := by
    funext j; fin_cases j; simp [W,Bootstrapping.SemitermVec.q]
  have eT : ((Bootstrapping.Semiterm.subst W.q)⨟ fun j => (⌜(![(#6 : ClosedSemiterm ℒₒᵣ 7), #3,#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 7)) = ![K.bShift,r.bShift,#'0] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  simpa only [B,jointTerminalBody,openVectorAndGraph,openTerminalAt,openJointTerminal,
    openJointTerminalBody,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,
    quoteSubst,Bootstrapping.Semiformula.substs_substs,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_and,
    eJ,eTp,eTq,eO,eM,eN,eT] using H

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem openJointTerminalBody_free (K r m n : Tm V) :
    (openJointTerminalBody K r m n).free =
      openVectorAndGraph (&'0) m.shift n.shift ⋏ openMatrixTest m.shift ⋏ openMatrixTest n.shift ⋏
      openTerminalAt K.shift r.shift (&'0) := by
  simp [openJointTerminalBody,openVectorAndGraph,openMatrixTest,openTerminalAt,
    Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs,quote_shift_fixed,
    ← Bootstrapping.Semiterm.bShift_shift_comm]

end
end PropSnd.NumeralRule.PositiveHistory
