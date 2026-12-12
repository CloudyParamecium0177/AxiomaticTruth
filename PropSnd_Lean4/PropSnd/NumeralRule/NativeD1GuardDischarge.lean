import PropSnd.NumeralRule.NativeD1IterateProof

/-! From a certified old-syntax wire to a proof of a box. The coefficient
is a single fixed PA proof for a fixed wire; the instance is obtained using
the wire's actual computed graph derivation, not a proof search. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (Circuit seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold

open NativeGroundBoxSeed (guard body consequent seedState seedState_checked)
open private gterm from PropSnd.NumeralRule.NativeGroundBoxSeed
open private oneSeed seeded triple A from PropSnd.NumeralRule.NativeSentenceProofFold
open NamedEncode PropSnd.Arithmetic.Code PropSnd.Witness WitnessVectorBase

def Transports (w : Wire) (G : Rel) : Prop :=
  ∀ {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (i K : M),
    Semiformula.Evalbm M ![w.value.eval ⟪i,K⟫,i,K] G

theorem self_transport (w : Wire) : Transports w w.relation :=
  fun i K => (w.exactGraph _ i K).mpr rfl

def convertCoeff (w : Wire) (G : Rel) : Rel :=
  “z K i. !(w.relation) z i K → !(normalFormula G) z i K”

theorem pa_convertCoeff (w : Wire) (G : Rel) (h : Transports w G) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' convertCoeff w G := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,convertCoeff,tripleSlots]
  intro i K z hz
  rw [w.exactGraph] at hz
  rw [normalFormula_eval,hz]
  exact h i K

theorem convert_literal (w : Wire) (G : Rel) (z i K : V) :
    ((⌜convertCoeff w G⌝ : F V 3).subst ![SNum z,SNum K,SNum i]) =
      (at3 w.relation z i K ➝ at3 (normalFormula G) z i K) := by
  simp [convertCoeff,at3,Semiformula.imp_def]
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 := ![SNum z,SNum K,SNum i]
  exact ⟨reindex w.relation ![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1] v
      ![SNum z,SNum i,SNum K] (by intro j; fin_cases j <;> simp [v]),
    reindex (normalFormula G) ![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1] v
      ![SNum z,SNum i,SNum K] (by intro j; fin_cases j <;> simp [v])⟩

def convertP (w : Wire) (G : Rel) (h : Transports w G) : Program :=
  let d := .call (oneSeed (convertCoeff w G) (pa_convertCoeff w G h))
    (triple (.fst .arg) (.snd .arg) w.value)
  .fst (mp d w.certificate)

attribute [local irreducible] mpState oneSeed normalFormula

theorem convertP_checked (w : Wire) (G : Rel) (h : Transports w G) (i K : V) :
    Proof 0 ((convertP w G h).eval ⟪i,K⟫) (encodeFormula (guard G (w.value.eval ⟪i,K⟫) i K)) := by
  let z := w.value.eval ⟪i,K⟫
  let d := (oneSeed (convertCoeff w G) (pa_convertCoeff w G h)).eval (?[i,K,z] : V)
  have hd := seeded (convertCoeff w G) (pa_convertCoeff w G h) i K z
  have ht : π₂ d = (at3 w.relation z i K ➝ at3 (normalFormula G) z i K).val :=
    hd.2.trans (congrArg (fun f : F V 0 => f.val) (convert_literal w G z i K))
  have hm := checkedState (p:=at3 w.relation z i K) (q:=at3 (normalFormula G) z i K)
    hd.1 ht (w.checked i K)
  have ev : (convertP w G h).eval ⟪i,K⟫ = π₁ (mpState.eval ⟪d,w.certificate.eval ⟪i,K⟫⟫) := by
    simp only [convertP,mp,Program.eval_fst,Program.eval_snd,Program.eval_call,Program.eval_pair,
      Program.eval_arg,pi₁_pair,pi₂_pair,triple,A,Program.eval_plus,Program.eval_one,
      Program.eval_zero,←adjoin_def]
    dsimp only [d,z]
  rw [ev,gterm]
  exact hm.1

def removeGuard (s c : Program) : Program :=
  let input := Program.pair (.fst .arg) (.fst (.snd .arg))
  mp s (.call c input)

theorem removeGuard_checked (s c : Program) (i K J g t : V)
    (hs : Proof 0 (π₁ (s.eval ⟪i,K,J⟫)) (encodeFormula (imp g t)) ∧
      π₂ (s.eval ⟪i,K,J⟫) = encodeFormula (imp g t))
    (hc : Proof 0 (c.eval ⟪i,K⟫) (encodeFormula g)) :
    let u := (removeGuard s c).eval ⟪i,K,J⟫
    Proof 0 (π₁ u) (encodeFormula t) ∧ π₂ u = encodeFormula t := by
  have e := hs.2
  rw [encode_imp,(encode_signed _).2.2] at e
  have hd : Proof 0 (π₁ (s.eval ⟪i,K,J⟫)) (π₂ (s.eval ⟪i,K,J⟫)) := hs.2.symm ▸ hs.1
  have hh := (mpState_checked (encode_signed g).1 (encode_signed t).1 e hd hc).symm
  simp only [removeGuard,mp,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair]
  exact hh

def boxedState (w : Wire) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' body w.relation) : Program :=
  removeGuard (seedState w.relation d w.value) (convertP w w.relation (self_transport w))

theorem boxedState_checked (w : Wire) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' body w.relation)
    (i K J : V) :
    let t := encodeFormula (Internal.atCode vectorNamedProvability 0 J (w.value.eval ⟪i,K⟫))
    let u := (boxedState w d).eval ⟪i,K,J⟫
    Proof 0 (π₁ u) t ∧ π₂ u = t :=
  removeGuard_checked _ _ i K J _ _ (seedState_checked w.relation d w.value i K J)
    (convertP_checked w w.relation (self_transport w) i K)

end
end PropSnd.NumeralRule.NativeD1Wire
