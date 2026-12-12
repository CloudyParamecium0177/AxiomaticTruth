import PropSnd.NumeralRule.NativeDeductionRangeMonotone
import PropSnd.NumeralRule.NativeDeductionMonoSpecialize

namespace PropSnd.NumeralRule.NativeMonoIteration
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpenRankMono NativeDeductionRangeMonotone WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

def iterate (base step : Program) : Program :=
  .recN base (.call step (.pair Program.k (.pair (.fst Program.par)
    (.pair (.snd Program.par) Program.acc))))

def target : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let v := Program.snd (.snd .arg)
  let P := Program.call (rankMatrixP vectorNamedProvability) (.pair i K)
  let Q := Program.call (rankMatrixP vectorNamedProvability) (.pair i (.snoc K v))
  let o := Program.plus (.pair (.constant 5) (.pair (.call nativeNegProgram P) Q)) .one
  .plus (.pair (.constant 6) o) .one

theorem target_exact (i K v : V) : target.eval ⟪i,K,v⟫ = monoTarget i K (concat K v) := by
  have en := nativeNegCode_exact (rankMatrix vectorNamedProvability i K).isSemiformula.isUFormula
  change nativeNegProgram.eval (rankMatrix vectorNamedProvability i K).val = _ at en
  simp only [target,Program.eval_call,Program.eval_plus,Program.eval_constant,Program.eval_fst,
    Program.eval_snd,Program.eval_pair,Program.eval_arg,Program.eval_one,Program.eval_snoc,
    pi₁_pair,pi₂_pair,rankMatrixP_eval,en,monoTarget,qqOr,qqAll]
  rfl

theorem iterate_checked (z s : Program) (K v : V)
    (hz : Proof 0 (z.eval ⟪K,v⟫) (monoTarget 0 K (concat K v)))
    (hs : ∀ i d : V, Proof 0 d (monoTarget i K (concat K v)) →
      Proof 0 (s.eval ⟪i,K,v,d⟫) (monoTarget (i+1) K (concat K v))) (i : V) :
    Proof 0 ((iterate z s).eval ⟪i,K,v⟫) (monoTarget i K (concat K v)) := by
  let PA := (𝗣𝗔 : ArithmeticTheory)
  have h : ∀ j : V, PA.Proof ((iterate z s).eval ⟪j,K,v⟫) (target.eval ⟪j,K,v⟫) := by
    apply paInd
    · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
      unfold PA
      arith_def
    · rw [target_exact]
      simpa only [iterate,Program.eval_rec_zero] using (proof_empty _ _).mp hz
    · intro j ih
      rw [target_exact] at ih ⊢
      have hh := hs j _ ((proof_empty _ _).mpr ih)
      simpa only [iterate,Program.eval_rec_succ,Program.eval_call,Program.eval_pair,Program.eval_fst,
        Program.eval_snd,Program.eval_arg,Program.k,Program.par,Program.acc,pi₁_pair,pi₂_pair] using
        (proof_empty _ _).mp hh
  exact (proof_empty _ _).mpr ((target_exact i K v) ▸ h i)

#print axioms target_exact
#print axioms iterate_checked
end
end PropSnd.NumeralRule.NativeMonoIteration
