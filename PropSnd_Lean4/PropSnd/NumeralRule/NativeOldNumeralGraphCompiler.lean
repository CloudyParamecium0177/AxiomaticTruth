import PropSnd.NumeralRule.NativeOldNumeralGraphStep
import PropSnd.NumeralRule.NativeSentenceProofFold

namespace PropSnd.NumeralRule.NativeOldNumeralGraph
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeProofNumeralSpecialize FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

open NativeLiteralVectorImp (tagNumeral)
open private tagNumeral_inst subst_quote_closed from PropSnd.NumeralRule.NativeLiteralVectorImpTarget
open private oneSeed seeded triple A checkedState checkedNext zeroSemiterm oneSemiterm
  from PropSnd.NumeralRule.NativeSentenceProofFold

attribute [local irreducible] G

def instanceF (y x : V) : F V 0 := (⌜G⌝ : F V 2).subst ![SNum y,SNum x]

private theorem body_exact (z x y : V) (hz : z = y*4+2) :
    ((⌜body⌝ : F V 3).subst ![SNum z,SNum x,SNum y]) =
      (NativeLiteralMulAddGraph.targetF y 4 2 ➝ instanceF y x ➝ instanceF z (x+1)) := by
  unfold body instanceF NativeLiteralMulAddGraph.targetF
  simp [Semiformula.imp_def]
  refine ⟨?_,?_,?_⟩
  · rw [←hz]
    exact subst_quote_closed NativeLiteralMulAddGraph.graph
      ![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,tagNumeral 4,tagNumeral 2]
      ![SNum z,SNum x,SNum y] ![SNum z,SNum y,SNum 4,SNum 2]
      (by intro i; fin_cases i <;> simp [tagNumeral_inst, Nat.cast_ofNat])
  · exact subst_quote_closed G ![(#2 : ClosedSemiterm ℒₒᵣ 3),#1]
        ![SNum z,SNum x,SNum y] ![SNum y,SNum x] (by intro i; fin_cases i <;> simp)
  · exact subst_quote_closed G ![(#0 : ClosedSemiterm ℒₒᵣ 3),‘(#1 + 1)’]
        ![SNum z,SNum x,SNum y] ![SNum z,SNum (x+1)] (by
          intro i; fin_cases i
          · simp
          · apply Bootstrapping.Semiterm.ext
            simp [SNum,successorNumeral_succ, Bootstrapping.Arithmetic.one])

private theorem base_exact : (⌜base⌝ : F V 0) = instanceF (0:V) 0 := by
  have h := subst_quote_closed G
    ![(‘0’ : ClosedSemiterm ℒₒᵣ 0),‘0’] (![] : Bootstrapping.SemitermVec V ℒₒᵣ 0 0)
    ![SNum (0:V),SNum 0] (by intro i; fin_cases i <;> simp [zeroSemiterm])
  simpa [base,instanceF] using h

open private rawFormulaTarget literal_target from PropSnd.NumeralRule.NativeSentenceProofFold

attribute [local irreducible] base body instanceF
def proofTargetP : Program := .call (rawFormulaTarget G) (.pair (.num .arg) .arg)

theorem proofTargetP_exact (x : V) : proofTargetP.eval x = (instanceF (Code.num x) x).val := by
  unfold proofTargetP instanceF
  rw [Program.eval_call,Program.eval_pair,Program.eval_arg]
  have hm : (Program.num .arg).eval x = Code.num x := NativeLobOpaqueDiagonal.oldNumeralP_exact x
  rw [hm]
  exact literal_target G (Code.num x) x

def initP : Program := .pair (.constant (⌜pa_base.get⌝ : Nat)) (.constant (⌜base⌝ : Nat))

def stepP : Program :=
  let x := Program.k
  let y := Program.call NativeLobOpaqueDiagonal.oldNumeralP x
  let z := Program.call NativeLobOpaqueDiagonal.oldNumeralP (.plus x .one)
  let major := Program.call (oneSeed body pa_closure) (triple y x z)
  let affine := Program.call NativeLiteralMulAddGraph.mulAddProof
    (.pair y (.pair (.constant 4) (.constant 2)))
  let half := Program.call mpState (.pair major affine)
  .call mpState (.pair half (.fst Program.acc))

def stateP : Program := .recN initP stepP

def proofP : Program := .fst (.call stateP (.pair .arg .zero))

theorem proofP_primrec : Primrec (Native.run proofP) := Native.run_primrec _

set_option maxHeartbeats 250000 in
private theorem init_checked : Proof 0 (π₁ (initP.eval (0:V))) (instanceF 0 0).val := by
  simp only [initP,Program.eval_pair,Program.eval_constant,pi₁_pair,←base_exact]
  rw [proof_empty,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) pa_base.get

set_option maxHeartbeats 350000 in
private theorem step_checked (x s : V)
    (h : Proof 0 (π₁ s) (instanceF (Code.num x) x).val) :
    Proof 0 (π₁ (stepP.eval ⟪x,s,0⟫)) (instanceF (Code.num (x+1)) (x+1)).val := by
  let y := Code.num x
  let z := Code.num (x+1)
  have hz : z = y*4+2 := by
    dsimp only [y,z]
    rw [show Code.num (x+1) = Code.succ (Code.num x) from Code.shift_succ x 0]
    simp [Code.succ,mul_comm]
  let major := (oneSeed body pa_closure).eval (?[y,x,z]:V)
  let a := NativeLiteralMulAddGraph.targetF y (4:V) 2
  let b := instanceF y x
  let c := instanceF z (x+1)
  have hm := seeded body pa_closure y x z
  dsimp only at hm
  have ht : π₂ major = (a ➝ b ➝ c).val :=
    hm.2.trans (congrArg (fun f : F V 0 => f.val) (body_exact z x y hz))
  have ha := NativeLiteralMulAddGraph.mulAddProof_checked y (4:V) 2
  have hhalf := checkedState (p:=a) (q:=b ➝ c) hm.1 ht ha
  have hh := checkedNext (p:=b) (q:=c) hhalf h
  have ee : stepP.eval ⟪x,s,0⟫ = mpState.eval
      ⟪mpState.eval ⟪major,NativeLiteralMulAddGraph.mulAddProof.eval ⟪y,(4:V),2⟫⟫,π₁ s⟫ := by
    simp only [stepP,triple,A,Program.k,Program.acc,Program.eval_call,Program.eval_pair,
      Program.eval_plus,Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_one,
      Program.eval_constant,Program.eval_zero,NativeLobOpaqueDiagonal.oldNumeralP_exact,
      Nat.cast_ofNat,pi₁_pair,pi₂_pair,←adjoin_def]
    dsimp only [major,y,z]
  rw [ee]
  exact hh.1

set_option maxHeartbeats 500000 in
theorem proofP_checked (x : V) :
    (𝗣𝗔 : ArithmeticTheory).Proof (proofP.eval x) (proofTargetP.eval x) := by
  let P : V → Prop := fun n => (𝗣𝗔 : ArithmeticTheory).Proof
    (proofP.eval n) (proofTargetP.eval n)
  have h : ∀ n : V, P n := by
    apply paInd
    · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ
         ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
      dsimp only [P]
      arith_def
    · dsimp only [P]
      rw [proofTargetP_exact]
      simp only [proofP,Program.eval_fst,Program.eval_call,Program.eval_pair,Program.eval_arg,
        Program.eval_zero,stateP,Program.eval_rec_zero]
      rw [show Code.num (0:V) = 0 by simp [Code.num]]
      exact (proof_empty _ _).mp init_checked
    · intro n ih
      dsimp only [P] at ih ⊢
      rw [proofTargetP_exact] at ih ⊢
      simp only [proofP,Program.eval_call,Program.eval_fst,Program.eval_pair,Program.eval_arg,
        Program.eval_zero] at ih ⊢
      rw [show stateP.eval ⟪n+1,(0:V)⟫ = stepP.eval ⟪n,stateP.eval ⟪n,0⟫,0⟫ by
        unfold stateP; rw [Program.eval_rec_succ]]
      exact (proof_empty _ _).mp (step_checked n _ ((proof_empty _ _).mpr ih))
  exact h x

attribute [local irreducible] proofP proofTargetP
def verifies : Sentence ℒₒᵣ :=
  “∀ x, ∃ d f, !proofP.graph d x ∧ !proofTargetP.graph f x ∧
      !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

set_option maxHeartbeats 500000 in
theorem paVerifies : (𝗣𝗔 : ArithmeticTheory) ⊢ verifies := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simpa [verifies,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using
    (fun x : M => proofP_checked x)

end
end PropSnd.NumeralRule.NativeOldNumeralGraph
