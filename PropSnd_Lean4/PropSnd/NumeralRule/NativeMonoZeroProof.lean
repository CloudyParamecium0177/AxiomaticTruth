import PropSnd.NumeralRule.NativeMonoZeroSeed
import PropSnd.NumeralRule.NativeLiteralConcatProof
import PropSnd.NumeralRule.NativeDeductionRangeMonotone
import PropSnd.NumeralRule.NativeMonoZeroShape

namespace PropSnd.NumeralRule.NativeMonoZeroProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeProofNumeralSpecialize NativeMonoZeroSeed NativeOpenRankMono
open NativeDeductionRangeMonotone WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4500
set_option maxHeartbeats 1200000

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local notation "N" => NativeProofNumeralSpecialize.SNum
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
open private subst_closed_slots useMP_checked from PropSnd.NumeralRule.NativeLiteralConcatProof
open NativeMonoZeroShape
private def zeroProofNat : Nat := ⌜pa_seed.get⌝
private def zeroTargetNat : Nat := ⌜seed⌝

private def add (x xs : Program) : Program := .plus (.pair x xs) .one
private def zeroArgs : Program :=
  add (.fst .arg) (add (.snd .arg) (add (.snoc (.fst .arg) (.snd .arg)) .zero))

private def zeroFull : Program :=
  .call (binderFold 3)
    (.pair (.pair (.constant zeroProofNat) (.constant zeroTargetNat)) zeroArgs)

def zeroStateP : Program :=
  .call mpState (.pair (.call zeroFull .arg) (.call NativeLiteralConcatProof.concatProof .arg))

theorem zeroStateP_primrec : Primrec (Native.run zeroStateP) :=
  Native.run_primrec _

private theorem zeroSeedShape :
    (zeroTargetNat : V) = (∀' ∀' ∀' (⌜NativeMonoZeroSeed.body⌝ : F V 3)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) seed
  exact h.trans (by simp [seed,FirstOrder.Sentence.quote_eq])

private theorem zeroSeedProof :
    Proof 0 (zeroProofNat:V) (zeroTargetNat:V) := by
  rw [proof_empty]
  unfold zeroProofNat zeroTargetNat
  rw [FirstOrder.Sentence.coe_quote_eq_quote (V:=V) seed,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) pa_seed.get

private theorem zeroFull_exact (K v : V) :
    zeroFull.eval ⟪K,v⟫ =
      (binderFold 3).eval ⟪⟪(zeroProofNat:V),(zeroTargetNat:V)⟫,?[K,v,concat K v]⟫ := by
  simp only [zeroFull,zeroArgs,add,Program.eval_call,Program.eval_pair,Program.eval_constant,
    Program.eval_fst,Program.eval_snd,Program.eval_plus,Program.eval_one,Program.eval_zero,
    Program.eval_snoc,Program.eval_arg,pi₁_pair,pi₂_pair,←adjoin_def]

attribute [local irreducible] NativeMonoZeroSeed.body zeroProofNat zeroTargetNat binderFold in
private theorem zeroFull_valid (K v : V) :
    Proof 0 (π₁ (zeroFull.eval ⟪K,v⟫)) (π₂ (zeroFull.eval ⟪K,v⟫)) ∧
    π₂ (zeroFull.eval ⟪K,v⟫) =
      ((⌜NativeMonoZeroSeed.body⌝ : F V 3).subst ![N (concat K v),N v,N K]).val := by
  let B : F V 3 := ⌜NativeMonoZeroSeed.body⌝
  have ef : (zeroTargetNat : V) = (∀' ∀' ∀' B).val := zeroSeedShape
  have hd : Proof 0 (zeroProofNat:V) (zeroTargetNat:V) := zeroSeedProof
  have hp : Prefix 3 (zeroTargetNat:V) := by
    rw [ef]
    exact .succ (.succ (.succ (.zero B.isSemiformula.isUFormula)))
  have ht := binderFold_three_target (zeroProofNat:V) K v (concat K v) B
  rw [←ef] at ht
  rw [zeroFull_exact]
  exact ⟨binderFold_checked (0:V) 3 _ _ _ hp hd,ht⟩

private theorem zero_literal (K v : V) :
    ((⌜NativeMonoZeroSeed.body⌝ : F V 3).subst ![N (concat K v),N v,N K]) =
      (NativeLiteralConcatProof.targetF K v ➝ zeroTarget K v) := by
  let ts : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 :=
    ![N (concat K v),N v,N K]
  have heC := subst_closed_slots CG
      (![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1]) ts
      ![N (concat K v),N K,N v] (by intro i; fin_cases i <;> simp [ts])
  simp only [NativeMonoZeroSeed.body,NativeLiteralConcatProof.targetF,zeroTarget,
    LCWQIsoGödelQuote.imply,Bootstrapping.Semiformula.substs_imp]
  exact congrArg₂ (fun a b : F V 0 => a ➝ b) heC rfl

theorem zeroStateP_checked (K v : V) :
    Proof 0 (π₁ (zeroStateP.eval ⟪K,v⟫)) (π₂ (zeroStateP.eval ⟪K,v⟫)) ∧
    π₂ (zeroStateP.eval ⟪K,v⟫) = (zeroTarget K v).val := by
  let a := NativeLiteralConcatProof.targetF K v
  let b := zeroTarget K v
  have h := zeroFull_valid K v
  have he : π₂ (zeroFull.eval ⟪K,v⟫) = (a ➝ b).val :=
    h.2.trans (congrArg (fun z : F V 0 => z.val) (zero_literal K v))
  have hs := useMP_checked (p:=a) (q:=b) h.1 he (NativeLiteralConcatProof.concatProof_checked K v)
  have hp : Proof 0 (π₁ (zeroStateP.eval ⟪K,v⟫)) b.val := by
    simpa only [zeroStateP,Program.eval_call,Program.eval_pair,Program.eval_arg] using hs.1
  have hq : π₂ (zeroStateP.eval ⟪K,v⟫) = b.val := by
    simpa only [zeroStateP,Program.eval_call,Program.eval_pair,Program.eval_arg] using hs.2
  exact ⟨hq.symm ▸ hp,hq⟩


def zeroProofP : Program := .fst zeroStateP

theorem zeroProofP_checked (K v : V) :
    Proof 0 (zeroProofP.eval ⟪K,v⟫) (monoTarget 0 K (concat K v)) := by
  have h := zeroStateP_checked K v
  exact (h.2.trans (zeroTarget_exact K v)) ▸ h.1

#print axioms zeroProofP_checked
end
end PropSnd.NumeralRule.NativeMonoZeroProof
