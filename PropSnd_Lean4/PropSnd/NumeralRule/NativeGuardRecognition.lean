import PropSnd.NumeralRule.Internal
import PropSnd.Arithmetic.Legality
import PropSnd.Witness.Generator

/-! Exact Δ₁ presentations of the actual old sentence and matrix guards.
The executable test is bounded, but the literal guards used in the stage
generator are left unchanged. -/
namespace PropSnd.NumeralRule.NativeGuardRecognition
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

def probeStep : Program :=
  .condEq (.replace Program.k .zero Program.par) Program.par Program.acc .zero
def probeLoop : Program := .recN .one probeStep
def sentenceCheck : Program := .call probeLoop (.pair (.plus .arg .one) .arg)
def matrixCheck : Program := .call sentenceCheck (.allQ .zero .arg)

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem probeLoop_one (p n : V) :
    probeLoop.eval ⟪n,p⟫ = 1 ↔ ∀ x < n, replace x 0 p = p := by
  induction n using paInd
  · arith_def
  case z => simp [probeLoop]
  case step n ih =>
    rw [probeLoop, Program.eval_rec_succ]
    change probeStep.eval ⟪n, ⟪probeLoop.eval ⟪n,p⟫,p⟫⟫ = 1 ↔ _
    simp only [probeStep, Program.eval_condEq, interp_replace, Program.k, Program.par,
      Program.acc, Program.eval_fst, Program.eval_snd, Program.eval_arg, Program.eval_zero,
      pi₁_pair,pi₂_pair]
    by_cases h : replace n 0 p = p
    · rw [if_pos h,ih]
      refine ⟨fun H x hx => ?_,fun H x hx => H x (hx.trans (lt_add_one n))⟩
      rcases lt_or_eq_of_le ((lt_succ_iff_le).mp hx) with hl | rfl
      · exact H x hl
      · exact h
    · rw [if_neg h]
      exact ⟨fun e => (zero_ne_one e).elim, fun H => (h (H n (lt_add_one n))).elim⟩

theorem sentenceCheck_exact (p : V) : sentenceCheck.eval p = 1 ↔ Sent p := by
  rw [sentenceCheck,Program.eval_call,Program.eval_pair,Program.eval_plus,Program.eval_arg,
    Program.eval_one,probeLoop_one,sent_iff_bounded]
  simp only [lt_succ_iff_le]

theorem matrixCheck_exact (p : V) : matrixCheck.eval p = 1 ↔ Sent (allQ 0 p) := by
  simp [matrixCheck,sentenceCheck_exact]

/-- The fixed arithmetic Σ₁ and Π₁ codes, not replacement code equality. -/
def sentenceSigma : 𝚺₁.Semisentence 1 :=
  .mkSigma “p. !sentenceCheck.graph 1 p”
def sentencePi : 𝚷₁.Semisentence 1 :=
  .mkPi “p. ∀ z, !sentenceCheck.graph z p → z = 1”
def matrixSigma : 𝚺₁.Semisentence 1 :=
  .mkSigma “p. !matrixCheck.graph 1 p”
def matrixPi : 𝚷₁.Semisentence 1 :=
  .mkPi “p. ∀ z, !matrixCheck.graph z p → z = 1”

theorem sentenceSigma_exact (v : Fin 1 → V) :
    (V ⊧/v sentenceSigma.val) ↔ Sent (v 0) := by
  simp [sentenceSigma,(Program.impl sentenceCheck (V:=V)).spec.iff]
  exact eq_comm.trans (sentenceCheck_exact (v 0))

theorem sentencePi_exact (v : Fin 1 → V) :
    (V ⊧/v sentencePi.val) ↔ Sent (v 0) := by
  simp [sentencePi,(Program.impl sentenceCheck (V:=V)).spec.iff,sentenceCheck_exact]

theorem matrixSigma_exact (v : Fin 1 → V) :
    (V ⊧/v matrixSigma.val) ↔ Sent (allQ 0 (v 0)) := by
  simp [matrixSigma,(Program.impl matrixCheck (V:=V)).spec.iff]
  exact eq_comm.trans (matrixCheck_exact (v 0))

theorem matrixPi_exact (v : Fin 1 → V) :
    (V ⊧/v matrixPi.val) ↔ Sent (allQ 0 (v 0)) := by
  simp [matrixPi,(Program.impl matrixCheck (V:=V)).spec.iff,matrixCheck_exact]

theorem paSentenceSigma : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' (sentenceDef ⭤ sentenceSigma.val) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,sentenceSigma_exact,eval_sentence]

theorem paMatrixPi : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' (matrixTest ⭤ matrixPi.val) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,matrixPi_exact,matrixTest,eval_sentence,
    (Program.impl (Program.allQ .zero .arg) (V:=M)).spec.iff]

theorem paSentencePi : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' (sentenceDef ⭤ sentencePi.val) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,sentencePi_exact,eval_sentence]

theorem paMatrixSigma : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' (matrixTest ⭤ matrixSigma.val) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,matrixSigma_exact,matrixTest,eval_sentence,
    (Program.impl (Program.allQ .zero .arg) (V:=M)).spec.iff]

theorem sentenceCheck_primrec : Primrec (Native.run sentenceCheck) := Native.run_primrec _
theorem matrixCheck_primrec : Primrec (Native.run matrixCheck) := Native.run_primrec _

end PropSnd.NumeralRule.NativeGuardRecognition
