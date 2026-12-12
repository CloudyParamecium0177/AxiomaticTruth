import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeVectorDeductionSent
import PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero
open PropSnd.Definability

namespace PropSnd.NumeralRule.NativeOpenDeduction
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code FinitePAProof NativeProofNumeralSpecialize
open NativeVectorDeductionSeed
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open private subst_closed_slots checkedState checkedNext from PropSnd.NumeralRule.NativeReplaceCell
open private iGraph from PropSnd.NumeralRule.NativeVectorDeductionSeed
open private graph_eval from PropSnd.NumeralRule.NativeLiteralConcatProof

private abbrev IG : Semisentence ℒₒᵣ 3 :=
  NativeFixedNormalize.normalFormula (binaryApp (Program.imp (.fst .arg) (.snd .arg)))
private abbrev SG : Semisentence ℒₒᵣ 1 := NativeFixedNormalize.normalFormula sentenceDef
private abbrev CG : Semisentence ℒₒᵣ 3 := NativeLiteralConcatProof.graph

def zeroInner : Semisentence ℒₒᵣ 5 :=
  “!SG #1 → !IG #0 #3 #1 → (!N0 #2 #1 ↔ !N0 #4 #0)”

def zeroCore : Semisentence ℒₒᵣ 3 := ∀' ∀' zeroInner

def zeroMatrix : Semisentence ℒₒᵣ 3 := (CG ⇜ ![#0,#2,#1]) ➝ (SG ⇜ ![#1]) ➝ zeroCore

def zeroSeed : Sentence ℒₒᵣ := ∀' ∀' ∀' zeroMatrix

theorem pa_zeroSeed : (𝗣𝗔 : ArithmeticTheory) ⊢ zeroSeed := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ h
  have old : Semiformula.Evalbm M ![] dedSeed := models_of_provable h pa_dedSeed
  simp [dedSeed,NativeFixedNormalize.normalFormula_eval] at old
  change Semiformula.Evalbm M ![] zeroSeed
  simp [zeroSeed,zeroMatrix,zeroCore,zeroInner,NativeFixedNormalize.normalFormula_eval]
  intro K v J hC hv w hw
  have eC : (fun j => FirstOrder.Semiterm.val (standardModel M) ![J,v,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1] j)) = ![J,K,v] := by
    funext j; fin_cases j <;> rfl
  rw [eC,graph_eval] at hC
  have eI : (fun j => FirstOrder.Semiterm.val (standardModel M) ![imp v w,J,w,v,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 5),#3,#2] j)) = ![imp v w,v,w] := by
    funext j; fin_cases j <;> rfl
  have hI : Semiformula.Evalbm M ![imp v w,v,w] iGraph :=
    (PositiveHistory.vectorImpGraph_read _).mpr rfl
  have ha := old K v w J (imp v w) hv hw hC (by rw [eI]; exact hI)
  have eP : (fun j => FirstOrder.Semiterm.val (standardModel M) ![imp v w,J,w,v,K] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 5),#2] j)) = ![J,w] := by
    funext j; fin_cases j <;> rfl
  have ePR : (fun j => FirstOrder.Semiterm.val (standardModel M) ![imp v w,J,w,v,K] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#0] j)) = ![K,imp v w] := by
    funext j; fin_cases j <;> rfl
  rw [eP,ePR] at ha
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![imp v w,w,J,v,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 5),#1] j)) = ![J,w] := by
    funext j; fin_cases j <;> rfl
  have eQR : (fun j => FirstOrder.Semiterm.val (standardModel M) ![imp v w,w,J,v,K] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#0] j)) = ![K,imp v w] := by
    funext j; fin_cases j <;> rfl
  rw [eQ,eQR]
  exact ha

def zeroSeedNat : Nat := ⌜pa_zeroSeed.get⌝
def zeroSeedForm : Nat := ⌜zeroSeed⌝

private def add (x xs : Program) : Program := .plus (.pair x xs) .one
private def zeroArgs : Program :=
  add (.fst .arg) (add (.snd .arg) (add (.snoc (.fst .arg) (.snd .arg)) .zero))

private def zeroFull : Program := .call (binderFold 3)
  (.pair (.pair (.constant zeroSeedNat) (.constant zeroSeedForm)) zeroArgs)

def zeroState : Program :=
  let d := .call mpState (.pair (.call zeroFull .arg) (.call NativeLiteralConcatProof.concatProof .arg))
  .call mpState (.pair d (.call NativeReplaceFormula.absoluteSentProof (.snd .arg)))

def zeroStateTarget (K v : V) : F V 0 :=
  (⌜zeroCore⌝ : F V 3).subst ![SNum (concat K v),SNum v,SNum K]

theorem zeroState_primrec : Primrec (Native.run zeroState) := Native.run_primrec _

private theorem zeroFull_eval (K v : V) :
    zeroFull.eval ⟪K,v⟫ =
      (binderFold 3).eval ⟪⟪(zeroSeedNat:V),(zeroSeedForm:V)⟫,?[K,v,concat K v]⟫ := by
  simp [zeroFull,zeroArgs,add,adjoin_def]

private theorem zeroFull_checked (K v : V) :
    Proof 0 (π₁ (zeroFull.eval ⟪K,v⟫)) (π₂ (zeroFull.eval ⟪K,v⟫)) ∧
    π₂ (zeroFull.eval ⟪K,v⟫) =
      ((⌜zeroMatrix⌝ : F V 3).subst ![SNum (concat K v),SNum v,SNum K]).val := by
  let B : F V 3 := ⌜zeroMatrix⌝
  have ef : (zeroSeedForm : V) = (∀' ∀' ∀' B).val := by
    dsimp only [zeroSeedForm]
    rw [FirstOrder.Sentence.coe_quote_eq_quote (V:=V) zeroSeed]
    simp [B,zeroSeed,FirstOrder.Sentence.quote_eq]
  have hd : Proof 0 (zeroSeedNat:V) (zeroSeedForm:V) := by
    rw [proof_empty]
    change (𝗣𝗔 : ArithmeticTheory).Proof (↑(⌜pa_zeroSeed.get⌝ : Nat) : V) (↑(⌜zeroSeed⌝ : Nat):V)
    rw [coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ),FirstOrder.Sentence.coe_quote_eq_quote (V:=V) zeroSeed]
    exact proof_of_quote_proof (V:=V) pa_zeroSeed.get
  have hp : Prefix 3 (zeroSeedForm:V) := by
    rw [ef]
    exact .succ (.succ (.succ (.zero B.isSemiformula.isUFormula)))
  have ht := binderFold_three_target (zeroSeedNat:V) K v (concat K v) B
  rw [←ef] at ht
  rw [zeroFull_eval]
  exact ⟨binderFold_checked (0:V) 3 _ _ _ hp hd,ht⟩

private theorem zeroMatrix_literal (K v : V) :
    ((⌜zeroMatrix⌝ : F V 3).subst ![SNum (concat K v),SNum v,SNum K]) =
      (NativeLiteralConcatProof.targetF K v ➝ NativeSentenceProofFold.sentF v ➝
        zeroStateTarget K v) := by
  let ts : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 :=
    ![SNum (concat K v),SNum v,SNum K]
  have heC := subst_closed_slots CG
      (![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1]) ts
      ![SNum (concat K v),SNum K,SNum v] (by intro i; fin_cases i <;> simp [ts])
  have heS := subst_closed_slots SG
      (![(#1 : ClosedSemiterm ℒₒᵣ 3)]) ts ![SNum v]
      (by intro i; fin_cases i; simp [ts])
  simp only [zeroMatrix,NativeLiteralConcatProof.targetF, NativeSentenceProofFold.sentF,
    zeroStateTarget,LCWQIsoGödelQuote.imply,Bootstrapping.Semiformula.substs_imp]
  exact congrArg₂ (fun a b : F V 0 => a ➝ b) heC
    (congrArg₂ (fun a b : F V 0 => a ➝ b) heS rfl)

theorem zeroState_checked (K v : V) (hv : Code.Sent v) :
    Proof 0 (π₁ (zeroState.eval ⟪K,v⟫)) (π₂ (zeroState.eval ⟪K,v⟫)) ∧
    π₂ (zeroState.eval ⟪K,v⟫) = (zeroStateTarget K v).val := by
  let a := NativeLiteralConcatProof.targetF K v
  let b := NativeSentenceProofFold.sentF v
  let c := zeroStateTarget K v
  have h := zeroFull_checked K v
  have he : π₂ (zeroFull.eval ⟪K,v⟫) = (a ➝ b ➝ c).val :=
    h.2.trans (congrArg (fun z : F V 0 => z.val) (zeroMatrix_literal K v))
  have hs := checkedState (p:=a) (q:=b ➝ c) h.1 he (NativeLiteralConcatProof.concatProof_checked K v)
  have ht := checkedNext (p:=b) (q:=c) hs (NativeReplaceFormula.absoluteSent_checked v hv).1
  have htP : Proof 0
       (π₁ (zeroState.eval ⟪K,v⟫)) (zeroStateTarget K v).val := by
    simpa only [zeroState,Program.eval_call,Program.eval_pair,Program.eval_snd,Program.eval_arg,pi₂_pair,c] using ht.1
  have htQ : π₂ (zeroState.eval ⟪K,v⟫) = (zeroStateTarget K v).val := by
    simpa only [zeroState,Program.eval_call,Program.eval_pair,Program.eval_snd,Program.eval_arg,pi₂_pair,c] using ht.2
  exact ⟨htQ.symm ▸ htP,htQ⟩

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend
open private vectorZero_open from PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero
open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

def deductionBody (i K v : V) : F V 2 :=
    ((⌜SG⌝ : F V 1).subst ![#'1]) ➝
    ((⌜IG⌝ : F V 3).subst ![#'0,(SNum v).bShift.bShift,#'1]) ➝
    ((oneMatrix 0 (Internal.template WitnessVectorBase.vectorNamedProvability i (concat K v))).subst ![#'1] ⭤
     (oneMatrix 0 (Internal.template WitnessVectorBase.vectorNamedProvability i K)).subst ![#'0])

def deductionTarget (i K v : V) : F V 0 :=
  ∀' ∀' deductionBody i K v

private theorem numeral_bShift_subst (x : V) (u : Bootstrapping.Semiterm V ℒₒᵣ 2) :
    (SNum x).bShift.subst ![u] = (SNum x).bShift.bShift := by
  let vs : Bootstrapping.SemitermVec V ℒₒᵣ 1 2 := ![u]
  apply Bootstrapping.Semiterm.ext
  change termSubst ℒₒᵣ vs.val (termBShift ℒₒᵣ (successorNumeral x)) =
    termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral x))
  simp only [successorNumeral_termBShift,successorNumeral_termSubst x vs.isSemitermVec]

theorem zeroTarget_exact (K v : V) : zeroStateTarget K v = deductionTarget 0 K v := by
  let ts : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 := ![SNum (concat K v),SNum v,SNum K]
  let t : Bootstrapping.SemitermVec V ℒₒᵣ 5 2 := ts.q.q
  have eS : ((Bootstrapping.Semiterm.subst t)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 5)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![#'1] := by
    funext j; fin_cases j; simp [t,ts,Bootstrapping.SemitermVec.q]
  have eG : ((Bootstrapping.Semiterm.subst t)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 5),#3,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![#'0,(SNum v).bShift.bShift,#'1] := by
    funext j; fin_cases j <;> simp [t,ts,Bootstrapping.SemitermVec.q]
  have eP : ((Bootstrapping.Semiterm.subst t)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 5),#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![(SNum (concat K v)).bShift.bShift,#'1] := by
    funext j; fin_cases j <;> simp [t,ts,Bootstrapping.SemitermVec.q]
  have eQ : ((Bootstrapping.Semiterm.subst t)⨟ fun j => (⌜(![(#4 : ClosedSemiterm ℒₒᵣ 5),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 5)) = ![(SNum K).bShift.bShift,#'0] := by
    funext j; fin_cases j <;> simp [t,ts,Bootstrapping.SemitermVec.q]
  have H : (⌜zeroCore⌝ : F V 3) = ∀' ∀' (⌜zeroInner⌝ : F V 5) := by
    apply Bootstrapping.Semiformula.ext
    simp [zeroCore]
  simp only [zeroStateTarget,H,deductionTarget,Bootstrapping.Semiformula.substs_all]
  change (∀' ∀' ((⌜zeroInner⌝ : F V 5).subst t)) = _
  congr 2
  simp only [zeroInner,deductionBody,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.iff,quoteSubst,
    vectorZero_open,Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs,
    eS,eG]
  have hr (x : V) (u : Bootstrapping.Semiterm V ℒₒᵣ 2) :
      (Bootstrapping.Semiterm.subst ![u])⨟
          (![ (NativeFixedNormalize.SNum x).bShift,#'0] : Bootstrapping.SemitermVec V ℒₒᵣ 2 1) =
        ![(SNum x).bShift.bShift,u] := by
    funext j
    fin_cases j
    · exact numeral_bShift_subst x u
    · simp
  simp only [LogicalConnective.iff, Bootstrapping.Semiformula.substs_and,
    Bootstrapping.Semiformula.substs_imp, Bootstrapping.Semiformula.substs_substs,eP,eQ]
  rw [hr (concat K v) (#'1), hr K (#'0)]
  rfl

def zeroProofP : Program := .fst zeroState
def zeroTargetP : Program := .snd zeroState

def zeroVerification : Sentence ℒₒᵣ :=
  “∀ a K v, !pairDef a K v → !SG v → ∃ d f, !zeroProofP.graph d a ∧ !zeroTargetP.graph f a ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

theorem pa_verifiesZeroState : (𝗣𝗔 : ArithmeticTheory) ⊢ zeroVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have h (a K v : M) (ha : a = ⟪K,v⟫) (hv : Code.Sent v) :
      (𝗣𝗔 : ArithmeticTheory).Proof (zeroProofP.eval a) (zeroTargetP.eval a) := by
    subst a
    exact (proof_empty _ _).mp (zeroState_checked K v hv).1
  simpa [zeroVerification,models_iff,NativeFixedNormalize.normalFormula_eval,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using h



end
end PropSnd.NumeralRule.NativeOpenDeduction
