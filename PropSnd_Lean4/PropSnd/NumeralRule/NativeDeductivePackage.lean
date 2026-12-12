import PropSnd.NumeralRule.NativeDeductivePackShape
namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NativeProofNumeralSpecialize
open private subst_closed_slots checkedState checkedNext from PropSnd.NumeralRule.NativeReplaceCell
private abbrev CG := NativeLiteralConcatProof.graph

def packSeedNat : Nat := ⌜pa_packSeed.get⌝
def packSeedForm : Nat := ⌜packSeed⌝

private def add (x xs : Program) : Program := .plus (.pair x xs) .one
private def packArgs : Program :=
  add (.fst .arg) (add (.snd .arg) (add (.snoc (.fst .arg) (.snd .arg)) .zero))

private def packFull : Program := .call (binderFold 3)
  (.pair (.pair (.constant packSeedNat) (.constant packSeedForm)) packArgs)

def packState : Program :=
  let d := .call mpState (.pair (.call packFull .arg) (.call NativeLiteralConcatProof.concatProof .arg))
  .call mpState (.pair d (.call NativeReplaceFormula.absoluteSentProof (.snd .arg)))

theorem packState_primrec : Primrec (Native.run packState) := Native.run_primrec _

private theorem packFull_eval (K v : V) :
    packFull.eval ⟪K,v⟫ =
      (binderFold 3).eval ⟪⟪(packSeedNat:V),(packSeedForm:V)⟫,?[K,v,concat K v]⟫ := by
  simp [packFull,packArgs,add,adjoin_def]

private theorem packSeedShape :
    (packSeedForm : V) = (∀' ∀' ∀' (⌜packMatrix⌝ : NativeDeductive.F V 3)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) packSeed
  exact h.trans (by simp [packSeed,FirstOrder.Sentence.quote_eq])

private theorem packSeedProof : Proof 0 (packSeedNat:V) (packSeedForm:V) := by
  rw [proof_empty]
  unfold packSeedNat packSeedForm
  rw [FirstOrder.Sentence.coe_quote_eq_quote (V:=V) packSeed,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) pa_packSeed.get

attribute [local irreducible] packMatrix packSeedNat packSeedForm binderFold in
private theorem packFull_checked (K v : V) :
    Proof 0 (π₁ (packFull.eval ⟪K,v⟫)) (π₂ (packFull.eval ⟪K,v⟫)) ∧
    π₂ (packFull.eval ⟪K,v⟫) =
      ((⌜packMatrix⌝ : NativeDeductive.F V 3).subst ![SNum (concat K v),SNum v,SNum K]).val := by
  let B : NativeDeductive.F V 3 := ⌜packMatrix⌝
  have ef : (packSeedForm : V) = (∀' ∀' ∀' B).val := packSeedShape
  have hd : Proof 0 (packSeedNat:V) (packSeedForm:V) := packSeedProof
  have hp : Prefix 3 (packSeedForm:V) := by
    rw [ef]
    exact .succ (.succ (.succ (.zero B.isSemiformula.isUFormula)))
  have ht := binderFold_three_target (packSeedNat:V) K v (concat K v) B
  rw [←ef] at ht
  rw [packFull_eval]
  exact ⟨binderFold_checked (0:V) 3 _ _ _ hp hd,ht⟩

private theorem packMatrix_literal (K v : V) :
    ((⌜packMatrix⌝ : NativeDeductive.F V 3).subst ![SNum (concat K v),SNum v,SNum K]) =
      (NativeLiteralConcatProof.targetF K v ➝ NativeSentenceProofFold.sentF v ➝
        packTarget K v) := by
  let ts : Bootstrapping.SemitermVec V ℒₒᵣ 3 0 :=
    ![SNum (concat K v),SNum v,SNum K]
  have heC := subst_closed_slots CG
      (![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1]) ts
      ![SNum (concat K v),SNum K,SNum v] (by intro i; fin_cases i <;> simp [ts])
  have heS := subst_closed_slots SG
      (![(#1 : ClosedSemiterm ℒₒᵣ 3)]) ts ![SNum v]
      (by intro i; fin_cases i; simp [ts])
  simp only [packMatrix,NativeLiteralConcatProof.targetF, NativeSentenceProofFold.sentF,
    packTarget,LCWQIsoGödelQuote.imply,Bootstrapping.Semiformula.substs_imp]
  exact congrArg₂ (fun a b : NativeDeductive.F V 0 => a ➝ b) heC
    (congrArg₂ (fun a b : NativeDeductive.F V 0 => a ➝ b) heS rfl)

theorem packState_checked (K v : V) (hv : Code.Sent v) :
    Proof 0 (π₁ (packState.eval ⟪K,v⟫)) (π₂ (packState.eval ⟪K,v⟫)) ∧
    π₂ (packState.eval ⟪K,v⟫) = (packTarget K v).val := by
  let a := NativeLiteralConcatProof.targetF K v
  let b := NativeSentenceProofFold.sentF v
  let c := packTarget K v
  have h := packFull_checked K v
  have he : π₂ (packFull.eval ⟪K,v⟫) = (a ➝ b ➝ c).val :=
    h.2.trans (congrArg (fun z : NativeDeductive.F V 0 => z.val) (packMatrix_literal K v))
  have hs := checkedState (p:=a) (q:=b ➝ c) h.1 he (NativeLiteralConcatProof.concatProof_checked K v)
  have ht := checkedNext (p:=b) (q:=c) hs (NativeReplaceFormula.absoluteSent_checked v hv).1
  have htP : Proof 0
       (π₁ (packState.eval ⟪K,v⟫)) (packTarget K v).val := by
    simpa only [packState,Program.eval_call,Program.eval_pair,Program.eval_snd,Program.eval_arg,pi₂_pair,c] using ht.1
  have htQ : π₂ (packState.eval ⟪K,v⟫) = (packTarget K v).val := by
    simpa only [packState,Program.eval_call,Program.eval_pair,Program.eval_snd,Program.eval_arg,pi₂_pair,c] using ht.2
  exact ⟨htQ.symm ▸ htP,htQ⟩


end
end PropSnd.NumeralRule.NativeDeductive

