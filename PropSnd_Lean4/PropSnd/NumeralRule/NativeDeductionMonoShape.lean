import PropSnd.NumeralRule.PositiveHistoryOpenFreshProof
import PropSnd.NumeralRule.NativeOpenRankMonoPR

namespace PropSnd.NumeralRule.NativeDeductionMonoShape
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 850000

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend
open private openQuery quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof
private abbrev NR : Semisentence ℒₒᵣ 2 := normalFormula Internal.inRange

def witnessRange : F V 1 :=
  (⌜NR⌝ : F V 2).subst ![(Bootstrapping.Semiterm.fvar 0 : Bootstrapping.Term V ℒₒᵣ).bShift,#'0]

theorem open_query_shape {P : V} (hP : Only 0 P) :
    (openQuery P).free = (∀' ((witnessRange : F V 1) ➝ oneMatrix 0 P)) := by
  simp only [openQuery,witnessRange,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_all,Bootstrapping.Semiformula.shift_imp,
    Bootstrapping.Semiformula.shift_substs,quote_shift_fixed,oneMatrix_closed hP,
    Bootstrapping.Semiformula.substs_all,Bootstrapping.Semiformula.substs_imp,
    Bootstrapping.Semiformula.substs_substs]
  simp [Bootstrapping.SemitermVec.q]

open PositiveHistory
open private openTerminalMatrix openSuccessor_instance openTerminalMatrix_free
  from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof

local notation "BN" => NativeFixedNormalize.SNum
local notation "VAR0" => (Bootstrapping.Semiterm.fvar 0 : Bootstrapping.Term V ℒₒᵣ)

def freshTerminal (K : V) : F V 1 := openTerminalMatrix (BN K) VAR0

def rankPayload (i K : V) : F V 1 :=
  oneMatrix 0 (Internal.template WitnessVectorBase.vectorNamedProvability i K)

def freshQuery (i K : V) : F V 1 :=
  openQuery (Internal.template WitnessVectorBase.vectorNamedProvability i K)

theorem rankPayload_shift (i K : V) : (rankPayload i K).shift = rankPayload i K :=
  oneMatrix_closed (Internal.only_template _ K i)

theorem openedRank_successor (i K : V) :
    (rankPayload (i+1) K).free =
      (rankPayload i K).free ⋎ (∃' (freshTerminal K ⋏ freshQuery i K)) := by
  have e : rankPayload (i+1) K =
      openSuccessor K (Internal.template WitnessVectorBase.vectorNamedProvability i K) := by
    apply Bootstrapping.Semiformula.ext
    exact openSuccessor_exact i K
  unfold Bootstrapping.Semiformula.free
  simp only [rankPayload_shift]
  rw [e,openSuccessor_instance]
  rfl

theorem freshQuery_open (i K : V) :
    (freshQuery i K).free = ∀' ((witnessRange : F V 1) ➝ rankPayload i K) :=
  open_query_shape (Internal.only_template _ K i)

theorem freshTerminal_open (K : V) :
    (freshTerminal K).free =
      openTerminalAt (BN K) (Bootstrapping.Semiterm.fvar 1) VAR0 := by
  have hn : (BN K).shift = (BN K) := by
    apply Bootstrapping.Semiterm.ext
    exact PropSnd.Definability.successorNumeral_termShift K
  have hF : (Bootstrapping.Semiterm.fvar 0 : Bootstrapping.Term V ℒₒᵣ).shift =
      (Bootstrapping.Semiterm.fvar 1 : Bootstrapping.Term V ℒₒᵣ) := by
    apply Bootstrapping.Semiterm.ext
    simp [Bootstrapping.Semiterm.fvar]
  rw [freshTerminal,openTerminalMatrix_free,hn,hF]

open NativeOpenRankMono NativeOpen FinitePAProof
private abbrev Base := WitnessVectorBase.vectorNamedProvability

private def unpack (p : Program) := Program.snd (.minus p .one)
private def fstConn (p : Program) := Program.fst (unpack p)
private def sndConn (p : Program) := Program.snd (unpack p)
private def op (p : Program) := Program.call freeP p

def monoFieldsP : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let J := Program.snd (.snd .arg)
  let old := fun k => Program.call (rankMatrixP Base) (.pair i k)
  let next := fun k => Program.call (rankMatrixP Base) (.pair (.plus i .one) k)
  let nK := next K
  let nJ := next J
  let G := op nJ
  let bK := unpack (sndConn (op nK))
  let bJ := unpack (sndConn G)
  let T := fstConn bK
  let U := fstConn bJ
  let A := sndConn bK
  let B := sndConn bJ
  let r := Program.call nativeNegProgram (fstConn (unpack (op A)))
  .pair G (.pair (old K) (.pair (old J) (.pair T (.pair U
    (.pair A (.pair B (.pair r (.pair nK nJ))))))))

theorem monoFieldsP_primrec : Primrec (Native.run monoFieldsP) := Native.run_primrec _

theorem freeP_on_typed (A : F V 1) :
    freeP.eval A.val = A.free.val := by
  exact freeP_exact (by exact_mod_cast A.isSemiformula)

attribute [local irreducible] rankMatrixP freeP nativeNegProgram in
set_option maxHeartbeats 1400000 in
theorem monoFieldsP_exact (i K J : V) :
    monoFieldsP.eval ⟪i,K,J⟫ =
      ⟪(rankPayload (i+1) J).free.val,(rankPayload i K).val,(rankPayload i J).val,
        (freshTerminal K).val,(freshTerminal J).val,(freshQuery i K).val,
        (freshQuery i J).val,(witnessRange : F V 1).val,(rankPayload (i+1) K).val,
        (rankPayload (i+1) J).val⟫ := by
  have ep (h k : V) : (rankMatrixP Base).eval ⟪h,k⟫ = (rankPayload h k).val :=
    rankMatrixP_eval Base h k
  have hB : IsUFormula ℒₒᵣ (witnessRange : F V 1).val := witnessRange.isSemiformula.isUFormula
  have er : nativeNegProgram.eval (neg ℒₒᵣ (witnessRange : F V 1).val) =
      (witnessRange : F V 1).val := by
    change nativeNegCode (neg ℒₒᵣ (witnessRange : F V 1).val) = _
    rw [nativeNegCode_exact hB.neg,hB.neg_neg]
  have ef (k : V) :
      (rankPayload (i+1) k).free.val =
        (rankPayload i k).free.val ^⋎ (^∃ ((freshTerminal k).val ^⋏ (freshQuery i k).val)) := by
    rw [openedRank_successor]; rfl
  have eR : (freshQuery i K).free.val =
      ^∀ (neg ℒₒᵣ (witnessRange : F V 1).val ^⋎ (rankPayload i K).val) := by
    rw [freshQuery_open]; rfl
  simp only [monoFieldsP,op,unpack,fstConn,sndConn,Program.eval_pair,Program.eval_minus,Program.eval_plus,
    Program.eval_fst,Program.eval_snd,Program.eval_one,Program.eval_call,Program.eval_arg,pi₁_pair,pi₂_pair,
    ep,freeP_on_typed,ef,qqOr,qqEx,qqAnd,qqAll,add_tsub_cancel_right,eR,er]


end
end PropSnd.NumeralRule.NativeDeductionMonoShape
