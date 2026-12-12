import PropSnd.NumeralRule.NativeLobOpaqueGraphProof

namespace PropSnd.NumeralRule.NativeLobOpaqueDiagonal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeFixedNormalize NativeOpaqueCircuit FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open private guardExternal_eval guardExternal_subst from PropSnd.NumeralRule.NativeLobOpaqueProvability
open private oneSeed seeded triple A checkedState from PropSnd.NumeralRule.NativeSentenceProofFold
open private subst_quote_closed from PropSnd.NumeralRule.NativeLiteralVectorImpTarget

attribute [local irreducible] opaqueGraph guardExternal

def guardHitCoefficient : Semisentence ℒₒᵣ 3 :=
  “d b g. !(normalFormula opaqueGraph) d g b → !guardExternal d g b”

theorem pa_guardHitCoefficient : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' guardHitCoefficient := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,guardHitCoefficient]
  intro g b d h
  have e : (fun i => FirstOrder.Semiterm.val (standardModel M) ![d,b,g] Empty.elim
      (![#0,#2,#1] i)) = ![d,g,b] := by
    funext i; fin_cases i <;> simp
  rw [e,normalFormula_eval,opaqueGraph_exact] at h
  rw [e,guardExternal_eval]
  exact h

private theorem guardHit_literal (d g b : V) :
    ((⌜guardHitCoefficient⌝ : F V 3).subst ![SNum d,SNum b,SNum g]) =
      (normGraphF d g b ➝ (literalGuardF g b).subst ![SNum d]) := by
  simp [guardHitCoefficient,normGraphF,Semiformula.imp_def]
  refine ⟨?_,?_⟩
  · exact subst_quote_closed (normalFormula opaqueGraph) ![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1]
      ![SNum d,SNum b,SNum g] ![SNum d,SNum g,SNum b] (by intro i; fin_cases i <;> simp)
  · exact (subst_quote_closed guardExternal ![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1]
      ![SNum d,SNum b,SNum g] ![SNum d,SNum g,SNum b] (by intro i; fin_cases i <;> simp)).trans
      (guardExternal_subst (SNum d) g b)

def guardHitSeedP : Program :=
  .call (oneSeed guardHitCoefficient pa_guardHitCoefficient)
    (triple (.fst .arg) (.snd .arg) opaqueWrapP)

def guardHitStateP : Program :=
  .call mpState (.pair guardHitSeedP normGraphProofP)

def guardHitProofP : Program := .fst guardHitStateP
def guardHitTargetP : Program := .snd guardHitStateP

theorem guardHitProofP_primrec : Primrec (Native.run guardHitProofP) := Native.run_primrec _

theorem guardHitStateP_checked (g b : V) :
    let s := guardHitStateP.eval ⟪g,b⟫
    Proof 0 (π₁ s) (π₂ s) ∧
      π₂ s = ((literalGuardF g b).subst ![SNum (opaqueWrap g b)]).val := by
  let d := opaqueWrap g b
  let coeff := (oneSeed guardHitCoefficient pa_guardHitCoefficient).eval (?[g,b,d]:V)
  have hs := seeded guardHitCoefficient pa_guardHitCoefficient g b d
  dsimp only at hs
  have ht : π₂ coeff = (normGraphF d g b ➝ (literalGuardF g b).subst ![SNum d]).val :=
    hs.2.trans (congrArg (fun f : F V 0 => f.val) (guardHit_literal d g b))
  have hh := checkedState hs.1 ht (normGraphProofP_checked g b)
  dsimp only
  have e : guardHitStateP.eval ⟪g,b⟫ = mpState.eval ⟪coeff,normGraphProofP.eval ⟪g,b⟫⟫ := by
    simp only [guardHitStateP,guardHitSeedP,triple,A,Program.eval_call,Program.eval_pair,
      Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_plus,Program.eval_one,
      Program.eval_zero,pi₁_pair,pi₂_pair,opaqueWrapP_exact,←adjoin_def]
    dsimp only [coeff,d]
  rw [e]
  exact ⟨hh.2.symm ▸ hh.1,hh.2⟩

theorem guardHitProofP_checked (g b : V) :
    (𝗣𝗔 : ArithmeticTheory).Proof (guardHitProofP.eval ⟪g,b⟫) (guardHitTargetP.eval ⟪g,b⟫) :=
  (proof_empty _ _).mp (guardHitStateP_checked g b).1

def guardHitVerification : Sentence ℒₒᵣ :=
  “∀ x, ∃ d f, !guardHitProofP.graph d x ∧ !guardHitTargetP.graph f x ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] guardHitProofP guardHitTargetP
theorem paVerifiesGuardHit : (𝗣𝗔 : ArithmeticTheory) ⊢ guardHitVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have h (x : M) :
      (𝗣𝗔 : ArithmeticTheory).Proof (guardHitProofP.eval x) (guardHitTargetP.eval x) := by
    rw [←pair_unpair x]
    exact guardHitProofP_checked _ _
  simpa [guardHitVerification,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using h

end
end PropSnd.NumeralRule.NativeLobOpaqueDiagonal
