import PropSnd.NumeralRule.NativeLobOpaqueGuardPR
import PropSnd.NumeralRule.NativeUniversalImpPR

namespace PropSnd.NumeralRule.NativeLobOpaqueDiagonal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeFixedNormalize NativeOpaqueCircuit FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open private oneSeed seeded triple A checkedState from PropSnd.NumeralRule.NativeSentenceProofFold
open private guardExternal_subst numShift from PropSnd.NumeralRule.NativeLobOpaqueProvability
open private quoteSubst from PropSnd.NumeralRule.NativeLobDiagonalSpecialization

def guardFunctionalF (d g b : V) : F V 0 :=
  ∀' (literalGuardF g b ⭤ ((SNum d).bShift ≐ Bootstrapping.Semiterm.bvar 0))

private theorem func_literal (d g b : V) :
    ((⌜functionExternal⌝ : F V 3).subst ![SNum d,SNum g,SNum b]) =
      ((literalGuardF g b).subst ![SNum d] ➝ guardFunctionalF d g b) := by
  have e0 : (⌜guardExternal⌝ : F V 3).subst
      ![SNum d,SNum g,SNum b] = (literalGuardF g b).subst ![SNum d] :=
    guardExternal_subst (SNum d) g b
  have e1 : (⌜guardExternal⌝ : F V 3).subst
      ![Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) (0:Fin 1),
          (SNum g).bShift,(SNum b).bShift] = literalGuardF g b := by
    have e := guardExternal_subst (Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) (0:Fin 1)) g b
    rw [Bootstrapping.Semiformula.subst_eq_self₁ (L:=ℒₒᵣ)] at e
    exact e
  simp [functionExternal,guardFunctionalF,quoteSubst,FirstOrder.Semiterm.empty_typed_quote_bvar,
    Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ),Bootstrapping.SemitermVec.q,
    Matrix.vecHead,Matrix.vecTail,Function.comp_def,e0,e1]

def functionalSeedP : Program :=
  .call (oneSeed functionExternal pa_guard_function)
    (triple (.snd .arg) (.fst .arg) opaqueWrapP)

def functionalStateP : Program :=
  .call mpState (.pair functionalSeedP guardHitProofP)

def functionalProofP : Program := .fst functionalStateP
def functionalTargetP : Program := .snd functionalStateP

theorem functionalProofP_primrec : Primrec (Native.run functionalProofP) :=
  Native.run_primrec _

attribute [local irreducible] guardHitProofP guardHitStateP

theorem functionalStateP_checked (g b : V) :
    let s := functionalStateP.eval ⟪g,b⟫
    Proof 0 (π₁ s) (π₂ s) ∧ π₂ s = (guardFunctionalF (opaqueWrap g b) g b).val := by
  let d := opaqueWrap g b
  let coeff := (oneSeed functionExternal pa_guard_function).eval (?[b,g,d]:V)
  have hs := seeded functionExternal pa_guard_function b g d
  dsimp only at hs
  have ht : π₂ coeff = ((literalGuardF g b).subst ![SNum d] ➝ guardFunctionalF d g b).val :=
    hs.2.trans (congrArg (fun f : F V 0 => f.val) (func_literal d g b))
  have hg := guardHitStateP_checked g b
  dsimp only at hg
  have H : Proof 0 (guardHitProofP.eval ⟪g,b⟫) ((literalGuardF g b).subst ![SNum d]).val := by
    rw [guardHitProofP,Program.eval_fst,←hg.2]
    exact hg.1
  have hh := checkedState hs.1 ht H
  dsimp only
  have e : functionalStateP.eval ⟪g,b⟫ = mpState.eval ⟪coeff,guardHitProofP.eval ⟪g,b⟫⟫ := by
    simp only [functionalStateP,functionalSeedP,triple,A,Program.eval_call,Program.eval_pair,
      Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_plus,Program.eval_one,
      Program.eval_zero,pi₁_pair,pi₂_pair,opaqueWrapP_exact,←adjoin_def]
    dsimp only [coeff,d]
  rw [e]
  exact ⟨hh.2.symm ▸ hh.1,hh.2⟩

theorem functionalProofP_checked (g b : V) :
    (𝗣𝗔 : ArithmeticTheory).Proof (functionalProofP.eval ⟪g,b⟫) (functionalTargetP.eval ⟪g,b⟫) :=
  (proof_empty _ _).mp (functionalStateP_checked g b).1

def functionalVerification : Sentence ℒₒᵣ :=
  “∀ x, ∃ d f, !functionalProofP.graph d x ∧ !functionalTargetP.graph f x ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] functionalProofP functionalTargetP
theorem paVerifiesGuardFunctional : (𝗣𝗔 : ArithmeticTheory) ⊢ functionalVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have h (x : M) :
      (𝗣𝗔 : ArithmeticTheory).Proof (functionalProofP.eval x) (functionalTargetP.eval x) := by
    rw [←pair_unpair x]
    exact functionalProofP_checked _ _
  simpa [functionalVerification,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using h

end
end PropSnd.NumeralRule.NativeLobOpaqueDiagonal
