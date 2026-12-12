import PropSnd.NumeralRule.NativeNegativeCore
import PropSnd.NumeralRule.NativeNegativeTarget
import PropSnd.NumeralRule.NativeJointRankAllPR

/-! Uniform proof generator of the guarded universal STEP invariant. An
internal recursion stores a derivation, and its checker comparison (not
truth of a stage) is the arithmetic induction formula. -/
namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpenRankMono NativeJointTerminal
open NativeDeductionMonoShape WitnessVectorBase PositiveHistory
open NativeD2Literal (conseq conseqProofP conseqTargetP conseqProofP_checked conseqTargetP_exact)
open NativeDeductive (F Form)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
private abbrev base := vectorNamedProvability

def stepP : Program :=
  let now := Program.fst .arg
  let i := Program.fst now
  let K := Program.snd now
  let d := Program.snd .arg
  let after := Program.pair (.plus i .one) K
  let offset := Program.pair i (.pair .one K)
  let M := Program.pair (.call (openRankMonoP base) offset) (.call (openRankMonoTargetP base) offset)
  let I := Program.pair d (.call target now)
  let C := Program.call packP now
  let J := Program.pair (.call allRankAndP after) (.call openRankAndCodeP after)
  let L := Program.pair (.call conseqProofP after) (.call conseqTargetP after)
  .call core (.pair M (.pair I (.pair C (.pair J (.pair L (.call target after))))))

theorem stepP_primrec : Primrec (Native.run stepP) := Native.run_primrec _

attribute [local irreducible] core Pat.tree target packP allRankAndP openRankAndCodeP
    openRankMonoP openRankMonoTargetP conseqProofP conseqTargetP in
theorem stepP_checked (i K d : V) (hd : Proof 0 d (statement i K).val) :
    Proof 0 (stepP.eval ⟪⟪i,K⟫,d⟫) (statement (i+1) K).val := by
  have hv := Pat.tree_valid (sig i K)
  rw [read_mono,read_old,read_join,read_link,read_next] at hv
  let c := packP.eval ⟪i,K⟫
  have he : π₂ c = (Pat.out (sig i K) Pat.pack).val := (packP_checked i K).2
  have hc : Proof 0 (π₁ c) (Pat.out (sig i K) Pat.pack).val := he ▸ (packP_checked i K).1
  have hm := openRankMonoP_checked base i 1 K
  rw [add_comm (1 : V) i] at hm
  have hh := core_checked hv hm hd hc (allRankAndP_checked (i+1) K) (conseqProofP_checked (i+1) K)
  rw [←he,pair_unpair] at hh
  simp only [stepP,Program.eval_call,Program.eval_fst,Program.eval_snd,Program.eval_pair,
    Program.eval_arg,Program.eval_plus,Program.eval_one,pi₁_pair,pi₂_pair,
    openRankMonoTargetP_exact,add_comm (1 : V) i,target_exact,openRankAndCodeP_exact,conseqTargetP_exact]
  exact hh

def proofP : Program := rankProofFoldP zeroP stepP

theorem proofP_primrec : Primrec (Native.run proofP) := Native.run_primrec _

attribute [local irreducible] rankProofFoldP zeroP stepP target in
theorem proofP_checked (i K : V) : Proof 0 (proofP.eval ⟪i,K⟫) (statement i K).val := by
  rw [←target_exact,proofP]
  refine rankProofFoldP_checked zeroP stepP target K ?_ ?_ i
  · rw [target_exact]
    exact zeroP_checked K
  · intro j d hd
    rw [target_exact] at hd ⊢
    exact stepP_checked j K d hd

end
end PropSnd.NumeralRule.NativeNegative
