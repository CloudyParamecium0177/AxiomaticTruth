import PropSnd.NumeralRule.NativeProofNumeralSpecialize
import PropSnd.NumeralRule.NativeModusPonensPR
import PropSnd.NumeralRule.FinitePAProofEmpty
import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Coding
namespace PropSnd.NumeralRule.NativeLiteralAddProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NativeProofNumeralSpecialize FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def Base : Sentence ℒₒᵣ := “∀ x, x + 0 = x”
private def Step : Sentence ℒₒᵣ := “∀ x y z, x + y = z → x + (y+1) = z+1”

private theorem paBase : (𝗣𝗔 : ArithmeticTheory) ⊢ Base := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [Base,models_iff]
private theorem paStep : (𝗣𝗔 : ArithmeticTheory) ⊢ Step := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [Step,models_iff,← add_assoc]

set_option maxHeartbeats 1200000

private def B : F V 1 :=
  let x : Bootstrapping.Semiterm V ℒₒᵣ 1 := Bootstrapping.Semiterm.bvar 0
  let z : Bootstrapping.Semiterm V ℒₒᵣ 1 := 𝕹 (0:V)
  x + z ≐ x
private def S : F V 3 :=
  let x : Bootstrapping.Semiterm V ℒₒᵣ 3 := Bootstrapping.Semiterm.bvar 2
  let y : Bootstrapping.Semiterm V ℒₒᵣ 3 := Bootstrapping.Semiterm.bvar 1
  let z : Bootstrapping.Semiterm V ℒₒᵣ 3 := Bootstrapping.Semiterm.bvar 0
  let o : Bootstrapping.Semiterm V ℒₒᵣ 3 := 𝕹 (1:V)
  (x+y ≐ z) ➝ (x+(y+o) ≐ z+o)

private theorem baseQuote : (⌜Base⌝ : V) = (∀' (B (V:=V))).val := by
  simp [Base,B,FirstOrder.Sentence.quote_eq]
private theorem stepQuote : (⌜Step⌝ : V) = (∀' ∀' ∀' (S (V:=V))).val := by
  simp [Step,S,FirstOrder.Sentence.quote_eq]

private def baseNat : Nat := ⌜paBase.get⌝
private def baseFormNat : Nat := ⌜Base⌝
private def stepNat : Nat := ⌜paStep.get⌝
private def stepFormNat : Nat := ⌜Step⌝

private theorem paNative {σ : Sentence ℒₒᵣ} (h : (𝗣𝗔 : ArithmeticTheory) ⊢ σ) :
    Proof 0 (↑(⌜h.get⌝ : Nat) : V) (⌜σ⌝ : V) := by
  rw [proof_empty,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) h.get

private def pn (p : Program) : Program := .call NamedEncode.encodeTermProgram (.num p)
private theorem pn_exact (p : Program) (e : V) : (pn p).eval e = successorNumeral (p.eval e) := by
  simpa [pn,Program.num,Program.shift,Program.loop,Code.num,Code.shift,NamedEncode.encodeTerm] using
    NamedEncode.encode_numeral (p.eval e)
private def adj (a b : Program) : Program := .plus (.pair a b) .one
private def cpair (t u : Program) : Program := adj t (adj u .zero)
private def tar (a b : Program) : Program :=
  let x := pn a
  let y := pn b
  let z := pn (.plus a b)
  let sum := .plus (.pair (.constant 2) (.pair (.constant 2) (.pair (.constant addIndex) (cpair x y)))) .one
  .plus (.pair (.constant 0) (.pair (.constant 2) (.pair (.constant eqIndex) (cpair sum z)))) .one

def target (a b : V) : V := qqEQ (qqAdd (successorNumeral a) (successorNumeral b))
  (successorNumeral (a+b))

private theorem tar_exact (a b : Program) (e : V) : (tar a b).eval e = target (a.eval e) (b.eval e) := by
  simp [target,tar,pn_exact,adj,cpair,adjoin_def,qqAdd,qqEQ,qqFunc,qqRel]

private def initial : Program := .fst (.call specializeState
  (.pair (.pair (.constant baseNat) (.constant baseFormNat)) .arg))

private theorem initial_ok (a : V) : Proof 0 (initial.eval a) (target a 0) := by
  have hNat : (baseFormNat : V) = (∀' (B (V:=V))).val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) Base).trans baseQuote
  have hd : Proof 0 (baseNat : V) (∀' (B (V:=V))).val := by
    rw [←baseQuote]
    exact paNative paBase
  have H := specializeState_checked a
    (show IsSemiformula (ℒₒᵣ : Language) (1:V) (B (V:=V)).val from by simpa only [Nat.cast_one] using (B (V:=V)).isSemiformula)
    hd
  have e : (B.subst ![SNum a]).val = target a 0 := by
    simp [B,target,SNum,successorNumeral_zero]
  simp only [initial,Program.eval_fst,Program.eval_call,Program.eval_pair,Program.eval_constant,Program.eval_arg]
  rw [hNat]
  have hp := H.2
  rw [H.1] at hp
  change Proof 0 _ (B.subst ![SNum a]).val at hp
  exact e ▸ hp

private def stepCert (a b c : Program) : Program :=
  .fst (.call (binderFold 3) (.pair (.pair (.constant stepNat) (.constant stepFormNat))
    (adj a (adj b (adj c .zero)))))

private theorem cert_ok (a b : V) :
    Proof 0 ((stepCert (.fst .arg) (.snd .arg) (.plus (.fst .arg) (.snd .arg))).eval ⟪a,b⟫)
      (neg ℒₒᵣ (target a b) ^⋎ target a (b+1)) := by
  have hNat : (stepFormNat : V) = (∀' ∀' ∀' (S (V:=V))).val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) Step).trans stepQuote
  have hd : Proof 0 (stepNat : V) (∀' ∀' ∀' (S (V:=V))).val := by
    rw [←stepQuote]
    exact paNative paStep
  have hp : Prefix 3 (∀' ∀' ∀' (S (V:=V))).val := .succ (.succ (.succ (.zero (S (V:=V)).isSemiformula.isUFormula)))
  simp only [stepCert,Program.eval_fst,Program.eval_snd,Program.eval_call,Program.eval_pair,
    Program.eval_constant,Program.eval_arg,pi₁_pair,pi₂_pair,adj,Program.eval_plus,
    Program.eval_one,Program.eval_zero,←adjoin_def]
  rw [hNat]
  have h0 := binderFold_checked (0:V) 3 _ _ (?[a,b,a+b]:V) hp hd
  rw [binderFold_three_target] at h0
  have qa := successorNumeral_closed a
  have qb := successorNumeral_closed b
  have qc := successorNumeral_closed (a+b)
  have ht : IsUTerm ℒₒᵣ (qqAdd (successorNumeral a) (successorNumeral b)) := by
    simp [qqAdd,qa.isUTerm,qb.isUTerm]
  have he := neg_eq ht qc.isUTerm
  simpa [S,SNum,target,Semiformula.imp_def,←successorNumeral_succ,←add_assoc,he] using h0

private def stepProg : Program :=
  let a := Program.par
  let b := Program.k
  let before := tar a b
  let after := tar a (.plus b .one)
  .call mpProofProgram
    (.pair before (.pair after (.pair (stepCert a b (.plus a b)) Program.acc)))

def addProof : Program := .recN initial stepProg

theorem addProof_primrec : Primrec (Native.run addProof) := Native.run_primrec _

private theorem target_isFormula (a b : V) : IsFormula ℒₒᵣ (target a b) := by
  have a₁ := successorNumeral_closed a
  have b₁ := successorNumeral_closed b
  have c₁ := successorNumeral_closed (a+b)
  simp [target,qqEQ,qqAdd,a₁,b₁,c₁]

private theorem addProof_zero (a : V) : addProof.eval ⟪(0:V),a⟫ = initial.eval a := by
  simp only [addProof,Program.eval_rec_zero]

private theorem addProof_next (a b : V) :
    addProof.eval ⟪b+1,a⟫ =
    mpProofProgram.eval ⟪target a b,target a (b+1),
      (stepCert (.fst .arg) (.snd .arg) (.plus (.fst .arg) (.snd .arg))).eval ⟪a,b⟫,
      addProof.eval ⟪b,a⟫⟫ := by
  have hs (d : V) : (stepCert Program.par Program.k (.plus Program.par Program.k)).eval ⟪b,d,a⟫ =
      (stepCert (.fst .arg) (.snd .arg) (.plus (.fst .arg) (.snd .arg))).eval ⟪a,b⟫ := by
    simp [stepCert,adj,Program.k,Program.par]
  simp only [addProof,Program.eval_rec_succ,stepProg,Program.eval_call,Program.eval_pair,tar_exact,
    Program.eval_plus,Program.eval_one,Program.k,Program.acc,Program.par,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
  simp only [Program.k,Program.par] at hs
  rw [hs]

private theorem addProof_native (a : V) : ∀ b : V,
    (𝗣𝗔 : ArithmeticTheory).Proof (addProof.eval ⟪b,a⟫) (target a b) := by
  haveI : 𝚺₁-Function₁ (successorNumeral : V → V) := succNum_defined.to_definable
  haveI : FirstOrder.Language.DefinableFunction₁ ℒₒᵣ (successorNumeral : V → V) := fromSigma
  haveI : FirstOrder.Language.DefinableRel ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
  apply paInd
  · unfold target
    arith_def
  · rw [addProof_zero]
    exact (proof_empty _ _).mp (initial_ok a)
  · intro b ih
    rw [addProof_next]
    apply (proof_empty _ _).mp
    exact mpProofProgram_checked (target_isFormula a b) (target_isFormula a (b+1)) (cert_ok a b)
      ((proof_empty _ _).mpr ih)

theorem addProof_checked (a b : V) : Proof 0 (addProof.eval ⟪b,a⟫) (target a b) :=
  (proof_empty _ _).mpr (addProof_native a b)


def addTarget : Program := tar (.snd .arg) (.fst .arg)

theorem addTarget_exact (a b : V) : addTarget.eval ⟪b,a⟫ = target a b := by
  simp only [addTarget,tar_exact,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]

def addVerification : Sentence ℒₒᵣ :=
  “∀ e, ∃ d f, !addProof.graph d e ∧ !addTarget.graph f e ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

theorem paVerifiesAddProof : (𝗣𝗔 : ArithmeticTheory) ⊢ addVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have H (e : M) : (𝗣𝗔 : ArithmeticTheory).Proof (addProof.eval e) (addTarget.eval e) := by
    rw [←pair_unpair e,addTarget_exact]
    exact addProof_native (π₂ e) (π₁ e)
  simpa [addVerification,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using H

#print axioms paVerifiesAddProof

#print axioms addProof_primrec
#print axioms addProof_checked
end
end PropSnd.NumeralRule.NativeLiteralAddProof

