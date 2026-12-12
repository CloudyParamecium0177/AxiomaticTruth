import PropSnd.NumeralRule.PositiveHistoryLobTailPR
import PropSnd.NumeralRule.FinitePAProofEmpty

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.NumeralRule.FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

/-- All three literal implications on the actual input (i,K,L,d,e).
The selector is external and is used only to fix one of three graphs. -/
def nativeLobTargetP (j : Fin 3) : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let L := Program.fst (.snd (.snd .arg))
  let bot := Program.neg (.eqn .zero .zero)
  let atR := fun w => Program.call (Internal.atProgram vectorNamedProvability) (.pair i (.pair K w))
  let p := atR (Program.imp (atR bot) bot)
  let q := atR L
  let r := atR bot
  .call encodeFormulaP (if j = 0 then Program.imp p q else if j = 1 then Program.imp q r else Program.imp p r)

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

set_option maxHeartbeats 1800000 in
theorem nativeLobTargetP_exact (j : Fin 3) (i K L d e : V) :
    let b := Code.neg (Code.eqn 0 0)
    let R := Internal.atCode vectorNamedProvability i K
    let p := R (imp (R b) b)
    let q := R L
    let r := R b
    (nativeLobTargetP j).eval ⟪i,K,L,d,e⟫ =
      encodeFormula (if j = 0 then imp p q else if j = 1 then imp q r else imp p r) := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  by_cases h₀ : j = 0 <;> by_cases h₁ : j = 1 <;>
    (simp only [nativeLobTargetP, encodeFormulaP_exact, interp_imp, Program.eval_call,
      Program.eval_pair, Program.eval_fst, Program.eval_snd, Program.eval_arg, Program.eval_zero,
      pi₁_pair, pi₂_pair, interp_neg, interp_eqn, Internal.eval_atProgram, h₀, h₁, h10, if_true, if_false])

/-- PA's own checker verifies the executable terminal splice, with genuinely
checked intermediate derivations supplied as inputs. -/
def verifiesNativeLobTail : Sentence ℒₒᵣ :=
  “∀ i k l d e v₁ v₂ v₃ v₄ f₁ f₂,
    !pairDef v₁ d e ∧ !pairDef v₂ l v₁ ∧ !pairDef v₃ k v₂ ∧ !pairDef v₄ i v₃ ∧
    !((nativeLobTargetP 0).graph) f₁ v₄ ∧ !((nativeLobTargetP 1).graph) f₂ v₄ ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f₁ ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma e f₂ →
    ∃ out f₃, !(nativeLobTailP.graph) out v₄ ∧ !((nativeLobTargetP 2).graph) f₃ v₄ ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma out f₃”

set_option maxHeartbeats 3000000 in
theorem paVerifiesNativeLobTail : (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesNativeLobTail := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verifiesNativeLobTail, models_iff, (Program.impl _).spec.iff,
    ← proof_empty]
  intro i k l d e v₁ v₂ v₃ v₄ f₁ f₂ h₁ h₂ h₃ h₄ hf₁ hf₂ hd he
  subst v₁ v₂ v₃ v₄ f₁ f₂
  change Proof 0 ((nativeLobTailP).eval _) ((nativeLobTargetP 2).eval _)
  change Proof 0 d ((nativeLobTargetP 0).eval _) at hd
  change Proof 0 e ((nativeLobTargetP 1).eval _) at he
  rw [nativeLobTargetP_exact] at hd he ⊢
  exact nativeLobTailP_checked hd he

end
end PropSnd.NumeralRule.PositiveHistory
