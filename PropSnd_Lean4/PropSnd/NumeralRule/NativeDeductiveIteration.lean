import PropSnd.NumeralRule.NativeDeductiveCore
import PropSnd.NumeralRule.NativeDeductivePackage
import PropSnd.NumeralRule.NativeDeductiveTarget
import PropSnd.NumeralRule.NativeListMonotonicity

/-! Genuine native recursion, with the PA checker itself as induction
invariant. The induction variable ranges over the entire model. -/
namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open NativeOpenDeduction NativeDeductionRangeMonotone

def stepP : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let v := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let kv := Program.pair K v
  let now := Program.pair i kv
  let after := Program.pair (.plus i .one) kv
  let M := Program.pair (.call NativeListMonotonicity.proofP now) (.call NativeMonoIteration.target now)
  let I := Program.pair d (.call target now)
  let C := Program.call packState kv
  .call core (.pair M (.pair I (.pair C (.call target after))))

theorem stepP_primrec : Primrec (Native.run stepP) := Native.run_primrec _

attribute [local irreducible] core target NativeListMonotonicity.proofP
  NativeMonoIteration.target packState in
theorem stepP_checked (i K v d : V) (hv : Code.Sent v)
    (h : Proof 0 d (deductionTarget i K v).val) :
    Proof 0 (stepP.eval ⟪i,K,v,d⟫) (deductionTarget (i+1) K v).val := by
  let A := sig i K v
  let c := packState.eval ⟪K,v⟫
  have hm : Proof 0 (NativeListMonotonicity.proofP.eval ⟪i,K,v⟫) (Pat.out A Pat.mono).val := by
    rw [show A = sig i K v from rfl,read_mono]
    exact NativeListMonotonicity.proofP_checked i K v
  have hi : Proof 0 d (Pat.out A Pat.old).val := by
    unfold A
    rw [read_old]
    exact h
  have he : π₂ c = (Pat.out A Pat.pack).val :=
    (packState_checked K v hv).2.trans (congrArg (fun f : Form V => f.val) (pack_exact i K v))
  have hc : Proof 0 (π₁ c) (Pat.out A Pat.pack).val := he ▸ (packState_checked K v hv).1
  have ho := core_instance A hm hi hc
  rw [←he, pair_unpair] at ho
  unfold A at ho
  rw [read_mono,read_old,read_next] at ho
  simp only [stepP,Program.eval_call,Program.eval_fst,Program.eval_snd,Program.eval_pair,
    Program.eval_arg,Program.eval_plus,Program.eval_one,pi₁_pair,pi₂_pair,
    NativeMonoIteration.target_exact,target_exact i K v hv,target_exact (i+1) K v hv]
  exact ho

/-- Input ⟪rank,K,v⟫. The result proves the guarded *biconditional*
over every pair (w,u), not just a family of numeral instances. -/
def proofP : Program := NativeMonoIteration.iterate zeroProofP stepP

theorem proofP_primrec : Primrec (Native.run proofP) := Native.run_primrec _

attribute [local irreducible] zeroProofP stepP target in
theorem proofP_checked (i K v : V) (hv : Code.Sent v) :
    Proof 0 (proofP.eval ⟪i,K,v⟫) (deductionTarget i K v).val := by
  let PA := (𝗣𝗔 : ArithmeticTheory)
  have h : ∀ j : V, PA.Proof (proofP.eval ⟪j,K,v⟫) (target.eval ⟪j,K,v⟫) := by
    apply paInd
    · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
      unfold PA
      arith_def
    · rw [target_exact _ _ _ hv,←zeroTarget_exact,←(zeroState_checked K v hv).2]
      have hz : Proof 0 (zeroProofP.eval ⟪K,v⟫) (π₂ (zeroState.eval ⟪K,v⟫)) := by
        unfold zeroProofP
        exact (zeroState_checked K v hv).1
      simpa only [proofP,NativeMonoIteration.iterate,Program.eval_rec_zero] using (proof_empty _ _).mp hz
    · intro j ih
      rw [target_exact _ _ _ hv] at ih ⊢
      have hh := stepP_checked j K v _ hv ((proof_empty _ _).mpr ih)
      simpa only [proofP,NativeMonoIteration.iterate,Program.eval_rec_succ,Program.eval_call,
        Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.k,
        Program.par,Program.acc,pi₁_pair,pi₂_pair] using (proof_empty _ _).mp hh
  exact (proof_empty _ _).mpr ((target_exact i K v hv) ▸ h i)

def verification : Sentence ℒₒᵣ :=
  “∀ i K v, !SG v → ∃ e b d f, !pairDef b K v ∧ !pairDef e i b ∧
    !proofP.graph d e ∧ !target.graph f e ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] proofP target in
theorem paVerifies : (𝗣𝗔 : ArithmeticTheory) ⊢ verification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verification,models_iff,SG,NativeFixedNormalize.normalFormula_eval,(Program.impl _).spec.iff]
  intro i K v hv
  change (𝗣𝗔 : ArithmeticTheory).Proof (proofP.eval ⟪i,K,v⟫) (target.eval ⟪i,K,v⟫)
  rw [target_exact _ _ _ hv]
  exact (proof_empty _ _).mp (proofP_checked i K v hv)
end
end PropSnd.NumeralRule.NativeDeductive

