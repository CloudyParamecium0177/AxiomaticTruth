import PropSnd.NumeralRule.NativeD2GuardShape
import PropSnd.NumeralRule.NativeD2Consequence

namespace PropSnd.NumeralRule.NativeD2Literal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NativeDeductive (Form F Valid Plan seqP seq stack discharge discharge_ok seqP_ok)
open NamedEncode WitnessVectorBase
open NativeProofNumeralSpecialize (SNum)

open NativeJointTerminal
open PropSnd.Arithmetic.Code (interp_imp interp_conj)
open private checkedState checkedNext from PropSnd.NumeralRule.NativeReplaceCell
open private adj arr useMP from PropSnd.NumeralRule.NativeLiteralPairProof

def guardSeed : Program :=
  let K := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.snd (.snd .arg)
  let t := Program.imp p q
  let A := Program.conj p t
  .call (fixedInst 6 (∀' ∀' ∀' ∀' ∀' ∀' guardBody) guardValid)
    (arr [K,p,q,t,A,.imp A q])

attribute [local irreducible] fixedInst guardBody in
theorem guardSeed_checked (K p q : V) :
    let t := guardSeed.eval ⟪K,p,q⟫
    Proof 0 (π₁ t) (π₂ t) ∧ π₂ t = (guardCut K p q).val := by
  have h := fixed6 guardBody guardValid K p q (Code.imp p q) (joint p q) (Code.imp (joint p q) q)
  dsimp only at h
  rw [guardShape] at h
  simp only [guardSeed,arr,List.foldr_cons,List.foldr_nil,adj,Program.eval_call,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_zero,Program.eval_one,
    Program.eval_plus,pi₁_pair,pi₂_pair,←adjoin_def,interp_imp,interp_conj]
  exact h

def guardState : Program :=
  let p := Program.fst (.snd .arg)
  let q := Program.snd (.snd .arg)
  let t := Program.imp p q
  let A := Program.conj p t
  let s := useMP (useMP guardSeed (.call NativeReplaceFormula.absoluteSentProof p))
    (.call NativeReplaceFormula.absoluteSentProof q)
  let r := useMP (useMP s (.call NativeLiteralVectorImp.impProof (.pair p q)))
    (.fst (.call jointLiteralStateP (.pair p t)))
  useMP r (.call NativeLiteralVectorImp.impProof (.pair A q))

attribute [local irreducible] guardSeed mpState NativeReplaceFormula.absoluteSentProof
  NativeLiteralVectorImp.impProof jointLiteralStateP in
theorem guardState_checked (K p q : V) (hp : Code.Sent p) (hq : Code.Sent q) :
    let t := guardState.eval ⟪K,p,q⟫
    Proof 0 (π₁ t) (guardF K p q).val ∧ π₂ t = (guardF K p q).val := by
  have h := guardSeed_checked K p q
  dsimp only [guardCut] at h
  have u := checkedState h.1 h.2 (NativeReplaceFormula.absoluteSent_checked p hp).1
  have v := checkedNext u (NativeReplaceFormula.absoluteSent_checked q hq).1
  have w := checkedNext v (NativeLiteralVectorImp.impProof_checked p q)
  have y := checkedNext w (jointLiteralStateP_checked p (Code.imp p q)).1
  have z := checkedNext y (NativeLiteralVectorImp.impProof_checked (joint p q) q)
  simp only [guardState,useMP,Program.eval_call,Program.eval_pair,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,interp_imp,interp_conj]
  exact z

/-- Discharge all ordinary obligations of (p ∧ (p → q)) → q once.
Neither proof code nor certificate for either input sentence is supplied. -/
def ordinaryState : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let p := Program.fst (.snd (.snd .arg))
  let q := Program.snd (.snd (.snd .arg))
  let t := Program.imp p q
  let A := Program.conj p t
  let a := Program.pair i (.pair K (.pair (numP A) (.pair (numP q) (numP (.imp A q)))))
  useMP (.pair (.call liftP a) (.call liftTargetP a)) (.fst (.call guardState (.snd .arg)))

def ordinaryF (i K p q : V) : Form V := R i K (SNum (joint p q)) ➝ R i K (SNum q)

attribute [local irreducible] liftP liftTargetP guardState numP mpState in
theorem ordinaryState_checked (i K p q : V) (hp : Code.Sent p) (hq : Code.Sent q) :
    let t := ordinaryState.eval ⟪i,K,p,q⟫
    Proof 0 (π₁ t) (ordinaryF i K p q).val ∧ π₂ t = (ordinaryF i K p q).val := by
  let A := joint p q
  let c := Code.imp A q
  let a := ⟪i,K,(SNum A).val,(SNum q).val,(SNum c).val⟫
  let s := ⟪liftP.eval a,liftTargetP.eval a⟫
  have h : Proof 0 (π₁ s) (guardF K p q ➝ ordinaryF i K p q).val ∧
      π₂ s = (guardF K p q ➝ ordinaryF i K p q).val := by
    simp only [s,pi₁_pair,pi₂_pair]
    exact ⟨lift_checked i K (SNum A) (SNum q) (SNum c),liftTargetP_exact i K (SNum A) (SNum q) (SNum c)⟩
  have e := checkedNext h (guardState_checked K p q hp hq).1
  simp only [ordinaryState,useMP,Program.eval_call,Program.eval_pair,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,numP_eval,interp_imp,interp_conj]
  exact e

end
end PropSnd.NumeralRule.NativeD2Literal

