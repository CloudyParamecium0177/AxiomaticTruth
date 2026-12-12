import PropSnd.NumeralRule.NativeD2ConsequenceShape

/-! Uniform arbitrary-term consequence under the actual terminal checker.
The arithmetic premise is not an assumption about a rank predicate. -/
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

open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PositiveHistory

private theorem liftTarget_succ (i K : V) (p q a : Tm V) :
    liftTarget (i+1) K p q a =
      (G K p q a ➝ (R i K p ⋎ d3FreshBranch i K p) ➝ (R i K q ⋎ d3FreshBranch i K q)) := by
  unfold liftTarget R
  rw [d3RankPred_succ,d3RankPred_succ]

def liftStep : Program :=
  let x := Program.fst .arg
  let y := Program.pair (.plus (.fst x) .one) (.snd x)
  let I := Program.pair (.snd .arg) (.call liftTargetP x)
  let C := Program.call freshState x
  .call (splice inherited) (.pair I (.pair C (.call liftTargetP y)))

attribute [local irreducible] liftTargetP freshState splice inherited in
theorem liftStep_checked (i K : V) (p q a : Tm V) (d : V)
    (hd : Proof 0 d (liftTarget i K p q a).val) :
    Proof 0 (liftStep.eval ⟪⟪i,K,p.val,q.val,a.val⟫,d⟫) (liftTarget (i+1) K p q a).val := by
  let x := ⟪i,K,p.val,q.val,a.val⟫
  let c := freshState.eval x
  have hc : Proof 0 (π₁ c) (freshTarget i K p q a).val := (freshState_checked i K p q a).1
  have e : π₂ c = (freshTarget i K p q a).val := (freshState_checked i K p q a).2
  have h : Valid [∼(liftTarget i K p q a),∼(freshTarget i K p q a),
      liftTarget (i+1) K p q a] inherited := by
    rw [liftTarget_succ]
    exact inherited_valid _ _ _ _ _
  have hs := splice_checked h hd hc
  rw [←e,pair_unpair] at hs
  simp only [liftStep,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_fst,
    Program.eval_snd,Program.eval_plus,Program.eval_one,pi₁_pair,pi₂_pair,liftTargetP_exact]
  exact hs

def liftP : Program :=
  .recN (.fst zeroState) (.call liftStep (.pair (.pair Program.k Program.par) Program.acc))

theorem liftP_primrec : Primrec (Native.run liftP) := Native.run_primrec _

attribute [local irreducible] zeroState liftStep liftTargetP in
theorem lift_checked (i K : V) (p q a : Tm V) :
    Proof 0 (liftP.eval ⟪i,K,p.val,q.val,a.val⟫) (liftTarget i K p q a).val := by
  let PA := (𝗣𝗔 : ArithmeticTheory)
  have h : ∀ j : V, PA.Proof (liftP.eval ⟪j,K,p.val,q.val,a.val⟫)
      (liftTargetP.eval ⟪j,K,p.val,q.val,a.val⟫) := by
    apply paInd
    · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
      unfold PA
      arith_def
    · rw [liftTargetP_exact]
      simpa only [liftP,Program.eval_rec_zero,Program.eval_fst] using
        (proof_empty _ _).mp (zeroState_checked K p q a).1
    · intro j ih
      rw [liftTargetP_exact] at ih ⊢
      have hh := liftStep_checked j K p q a _ ((proof_empty _ _).mpr ih)
      simpa only [liftP,Program.eval_rec_succ,Program.eval_call,Program.eval_pair,Program.eval_fst,
        Program.eval_snd,Program.eval_arg,Program.k,Program.par,Program.acc,pi₁_pair,pi₂_pair] using
        (proof_empty _ _).mp hh
  exact (proof_empty _ _).mpr ((liftTargetP_exact i K p q a) ▸ h i)

def verifyConsequence : Sentence ℒₒᵣ :=
  “∀ i K p q a t u v w,
    !(isSemiterm ℒₒᵣ).sigma 0 p ∧ !(isSemiterm ℒₒᵣ).sigma 0 q ∧ !(isSemiterm ℒₒᵣ).sigma 0 a ∧
    !pairDef t q a ∧ !pairDef u p t ∧ !pairDef v K u ∧ !pairDef w i v →
    ∃ d f, !liftP.graph d w ∧ !liftTargetP.graph f w ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] liftP liftTargetP in
theorem paVerifiesConsequence : (𝗣𝗔 : ArithmeticTheory) ⊢ verifyConsequence := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verifyConsequence,models_iff,(Program.impl _).spec.iff]
  intro i K p q a t u v w hp hq ha ht hu hv hw
  subst t u v w
  let x : Tm M := ⟨p,hp⟩
  let y : Tm M := ⟨q,hq⟩
  let z : Tm M := ⟨a,ha⟩
  change (𝗣𝗔 : ArithmeticTheory).Proof (liftP.eval ⟪i,K,x.val,y.val,z.val⟫)
    (liftTargetP.eval ⟪i,K,x.val,y.val,z.val⟫)
  rw [liftTargetP_exact]
  exact (proof_empty _ _).mp (lift_checked i K x y z)

end
end PropSnd.NumeralRule.NativeD2Literal

