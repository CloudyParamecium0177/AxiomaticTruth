import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeLiteralPairProof
import PropSnd.NumeralRule.NativeExistentialIntroPR

namespace PropSnd.NumeralRule.NativeLiteralMulAddGraph
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NativeProofNumeralSpecialize FinitePAProof NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Graph of the actual term-code tag arithmetic z=ax+i. -/
def graph : Semisentence ℒₒᵣ 4 :=
  “z x a i. ∃ w, x*a=w ∧ w+i=z”

omit [V ⊧ₘ* 𝗣𝗔] in
theorem graph_read (z x a i : V) :
    Semiformula.Evalbm V ![z,x,a,i] graph ↔ z = x*a+i := by
  simp [graph,eq_comm]


private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ n

def targetF (x a i : V) : F V 0 :=
  (⌜graph⌝ : F V 4).subst ![SNum (x*a+i),SNum x,SNum a,SNum i]

open private pn pn_exact adj cpair from PropSnd.NumeralRule.NativeLiteralAddProof

private def X := Program.fst .arg
private def A := Program.fst (.snd .arg)
private def I := Program.snd (.snd .arg)
private def W := Program.times X A
private def Z := Program.plus W I

private def func (idx : Nat) (x y : Program) : Program :=
  .plus (.pair (.constant 2) (.pair (.constant 2) (.pair (.constant idx) (cpair x y)))) .one
private def eqn (x y : Program) : Program :=
  .plus (.pair (.constant 0) (.pair (.constant 2) (.pair (.constant eqIndex) (cpair x y)))) .one
private def conj (x y : Program) : Program := .plus (.pair (.constant 4) (.pair x y)) .one
private def ex (x : Program) : Program := .plus (.pair (.constant 7) x) .one
private def b0 : Program := .plus (.pair .zero .zero) .one

private def matrixP : Program :=
  conj (eqn (func mulIndex (pn X) (pn A)) b0) (eqn (func addIndex b0 (pn I)) (pn Z))

private def mulIn := Program.pair A X
private def addIn := Program.pair I W
private def mult := Program.call NativeLiteralMulProof.mulTarget mulIn
private def addt := Program.call NativeLiteralAddProof.addTarget addIn
private def muld := Program.call NativeLiteralMulProof.mulProof mulIn
private def addd := Program.call NativeLiteralAddProof.addProof addIn
private def conjD : Program :=
  let s := .ins (conj mult addt) .zero
  let da := Program.plus (.pair (.ins mult s) (.pair (.constant 6) muld)) .one
  let db := Program.plus (.pair (.ins addt s) (.pair (.constant 6) addd)) .one
  .plus (.pair s (.pair (.constant 2) (.pair mult (.pair addt (.pair da db))))) .one

def mulAddProof : Program := .call existentialIntroProgram (.pair matrixP (.pair (pn W) conjD))
def mulAddTarget : Program := ex matrixP
theorem mulAddProof_primrec : Primrec (Native.run mulAddProof) := Native.run_primrec _

private def matrix (x a i : V) : F V 1 :=
  let b := Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) (0:Fin 1)
  ((SNum x).bShift * (SNum a).bShift ≐ b) ⋏
    (b + (SNum i).bShift ≐ (SNum (x*a+i)).bShift)

private theorem matrixP_exact (x a i : V) :
    matrixP.eval ⟪x,a,i⟫ = (matrix x a i).val := by
  simp [matrixP,matrix,X,A,I,W,Z,func,eqn,conj,b0,pn_exact,adj,cpair,SNum,adjoin_def,
    qqAdd,qqMul,qqEQ,qqFunc,qqRel,qqAnd,qqBvar,Bootstrapping.Semiterm.bvar,
    successorNumeral_termBShift]

private theorem targetF_exact (x a i : V) : targetF x a i = ∃' matrix x a i := by
  simp only [targetF,graph,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,
    Bootstrapping.Semiformula.substs_ex,Bootstrapping.Semiformula.substs_and]
  change (∃'
      (((⌜“(#2 * #3) = #0”⌝ : F V 5).subst (Bootstrapping.SemitermVec.q
        ![SNum (x*a+i),SNum x,SNum a,SNum i])) ⋏
      ((⌜“(#0 + #4) = #1”⌝ : F V 5).subst (Bootstrapping.SemitermVec.q
        ![SNum (x*a+i),SNum x,SNum a,SNum i])))) = ∃' matrix x a i
  simp [matrix,Bootstrapping.SemitermVec.q]

private theorem matrix_instance (x a i : V) :
    (matrix x a i).subst ![SNum (x*a)] =
      ((SNum x * SNum a ≐ SNum (x*a)) ⋏
        (SNum (x*a) + SNum i ≐ SNum (x*a+i))) := by
  simp [matrix]

theorem mulAddTarget_exact (x a i : V) :
    mulAddTarget.eval ⟪x,a,i⟫ = (targetF x a i).val := by
  simp [mulAddTarget,ex,matrixP_exact,targetF_exact,qqEx]

theorem mulAddProof_checked (x a i : V) :
    Proof 0 (mulAddProof.eval ⟪x,a,i⟫) (targetF x a i).val := by
  let M := matrix x a i
  let a₁ : F V 0 := SNum x * SNum a ≐ SNum (x*a)
  let a₂ : F V 0 := SNum (x*a) + SNum i ≐ SNum (x*a+i)
  have h1 : Proof 0 (NativeLiteralMulProof.mulProof.eval ⟪a,x⟫) a₁.val :=
    NativeLiteralMulProof.mulProof_checked x a
  have h2 : Proof 0 (NativeLiteralAddProof.addProof.eval ⟪i,x*a⟫) a₂.val :=
    NativeLiteralAddProof.addProof_checked (x*a) i
  have e1 : NativeLiteralMulProof.mulTarget.eval ⟪a,x⟫ = a₁.val :=
    NativeLiteralMulProof.mulTarget_exact x a
  have e2 : NativeLiteralAddProof.addTarget.eval ⟪i,x*a⟫ = a₂.val :=
    NativeLiteralAddProof.addTarget_exact (x*a) i
  have dc : conjD.eval ⟪x,a,i⟫ =
      conjProofCode a₁.val a₂.val (NativeLiteralMulProof.mulProof.eval ⟪a,x⟫)
        (NativeLiteralAddProof.addProof.eval ⟪i,x*a⟫) := by
    simp [conjD,mult,addt,muld,addd,mulIn,addIn,X,A,I,W,conj,conjProofCode,qqAnd,andIntro,wkRule,
      e1,e2,singleton_eq_insert,emptyset_def]
  have H := conjProofCode_ok a₁.isSemiformula a₂.isSemiformula h1 h2
  have hf : Proof 0 (conjD.eval ⟪x,a,i⟫) (substs1 ℒₒᵣ (successorNumeral (x*a)) M.val) := by
    rw [dc]
    change Proof 0 _ (M.subst ![SNum (x*a)]).val
    rw [show M = matrix x a i from rfl,matrix_instance]
    exact H
  have hm : IsSemiformula ℒₒᵣ 1 M.val := by exact_mod_cast M.isSemiformula
  have hz := existentialIntroProgram_checked hm (successorNumeral_closed (x*a)) hf
  simpa only [mulAddProof,Program.eval_call,Program.eval_pair,Program.eval_arg,
    pn_exact,W,X,A,Program.eval_times,Program.eval_fst,Program.eval_snd,pi₁_pair,
    pi₂_pair,matrixP_exact,targetF_exact] using hz

def mulAddVerification : Sentence ℒₒᵣ :=
  “∀ x a i, ∃ t u d f, !pairDef u a i ∧ !pairDef t x u ∧ !mulAddProof.graph d t ∧
    !mulAddTarget.graph f t ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

theorem paVerifiesMulAddGraph : (𝗣𝗔 : ArithmeticTheory) ⊢ mulAddVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [mulAddVerification,models_iff,(Program.impl _).spec.iff,mulAddTarget_exact]
  intro x a i
  exact (proof_empty _ _).mp (mulAddProof_checked x a i)

end
end PropSnd.NumeralRule.NativeLiteralMulAddGraph
