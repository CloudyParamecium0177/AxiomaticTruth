import PropSnd.NumeralRule.NativeQuantifierTranspose
import PropSnd.NumeralRule.NativeOpenFormulaProgram
import PropSnd.NumeralRule.FinitePAProofEmpty
import PropSnd.NumeralRule.FinitePremiseReverse

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private seqAll from PropSnd.NumeralRule.NativeQuantifierTranspose
open private seq_weaken from PropSnd.NumeralRule.FinitePremiseReverse

/-- Exact universal introduction on ⟪body,eigenvariable proof⟫.
The premise is the actual native opening at free variable zero, with
all old free variables shifted; the program cannot capture them. -/
def nativeAllIntroP : Program :=
  let m := .fst .arg
  let d := .snd .arg
  let s := .ins (.plus (.pair (.constant 6) m) .one) .zero
  let t := .ins (.call freeP m) (.call shiftSetP s)
  let h := .plus (.pair t (.pair (.constant 6) d)) .one
  .plus (.pair s (.pair (.constant 4) (.pair m h))) .one

theorem nativeAllIntroP_primrec : Primrec (Native.run nativeAllIntroP) :=
  Native.run_primrec _

theorem nativeAllIntroP_exact {m d : V} (hm : IsSemiformula ℒₒᵣ 1 m) :
    nativeAllIntroP.eval ⟪m,d⟫ =
      allIntro ({^∀ m} : V) m
        (wkRule (insert (free ℒₒᵣ m) (setShift ℒₒᵣ ({^∀ m} : V))) d) := by
  have hs : IsFormulaSet ℒₒᵣ ({^∀ m} : V) := by simp [hm]
  have eh := shiftSetP_exact ({^∀ m} : V) hs
  simp only [singleton_eq_insert,emptyset_def,qqAll] at eh
  simp [nativeAllIntroP,freeP_exact hm,eh,singleton_eq_insert,emptyset_def,
    qqAll,wkRule,allIntro]

theorem nativeAllIntroP_ok {K m d : V} (hm : IsSemiformula ℒₒᵣ 1 m)
    (hd : Proof K d (free ℒₒᵣ m)) :
    Proof K (nativeAllIntroP.eval ⟪m,d⟫) (^∀ m) := by
  rw [nativeAllIntroP_exact hm]
  let s : V := {^∀ m}
  have hs : IsFormulaSet ℒₒᵣ s := by simp [s,hm]
  have ht : IsFormulaSet ℒₒᵣ (insert (free ℒₒᵣ m) (setShift ℒₒᵣ s)) := by
    simp [hs,hm.free]
  apply seqAll hs (by simp [s])
  apply seq_weaken ht _ hd
  intro a ha
  simp at ha
  simp [ha]

def nativeAllTargetP : Program := .plus (.pair (.constant 6) .arg) .one

theorem nativeAllTargetP_exact (m : V) : nativeAllTargetP.eval m = ^∀ m := by
  simp [nativeAllTargetP,qqAll]

/-- PA verifies the exact graph of the executable constructor, not merely
that some universal-checker proof exists. -/
def nativeAllVerification : Sentence ℒₒᵣ :=
  “∀ m d f, !(isSemiformula ℒₒᵣ).sigma 1 m ∧ !freeP.graph f m ∧
      !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f →
    ∃ t e g, !pairDef t m d ∧ !nativeAllIntroP.graph e t ∧
      !nativeAllTargetP.graph g m ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma e g”

theorem paVerifiesNativeAllIntro : (𝗣𝗔 : ArithmeticTheory) ⊢ nativeAllVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] nativeAllVerification
  simp [nativeAllVerification,(Program.impl _).spec.iff,nativeAllTargetP_exact]
  intro m d hm hd
  change (𝗣𝗔 : ArithmeticTheory).Proof d (freeP.eval m) at hd
  rw [freeP_exact hm] at hd
  exact (proof_empty _ _).mp (nativeAllIntroP_ok hm ((proof_empty _ _).mpr hd))

end
end PropSnd.NumeralRule.FinitePAProof
