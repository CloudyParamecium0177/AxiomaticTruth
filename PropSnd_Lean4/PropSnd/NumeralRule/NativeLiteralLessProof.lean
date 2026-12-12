import PropSnd.NumeralRule.NativeProofNumeralSpecialize
import PropSnd.NumeralRule.NativeModusPonensPR
import PropSnd.NumeralRule.FinitePAProofEmpty
import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Coding
import PropSnd.NumeralRule.NativeOpenFormulaProgram
import PropSnd.NumeralRule.NativeModusPonensPR
import PropSnd.NumeralRule.NativeLiteralAddProof
import PropSnd.NumeralRule.NativeExistentialIntroPR

namespace PropSnd.NumeralRule.NativeLiteralLessProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NativeProofNumeralSpecialize FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def B (a b : V) : F V 1 :=
  let d : Bootstrapping.Semiterm V ℒₒᵣ 1 := Bootstrapping.Semiterm.bvar 0
  (d + 𝕹 (1:V) + (SNum a).bShift) ≐ (SNum b).bShift

def target (a b : V) : V := (∃' B a b).val

private def pn (p : Program) : Program := .call NamedEncode.encodeTermProgram (.num p)
private theorem pn_exact (p : Program) (e : V) : (pn p).eval e = successorNumeral (p.eval e) := by
  simpa [pn,Program.num,Program.shift,Program.loop,Code.num,Code.shift,NamedEncode.encodeTerm] using
    NamedEncode.encode_numeral (p.eval e)
private def adj (a b : Program) : Program := .plus (.pair a b) .one
private def cpair (t u : Program) : Program := adj t (adj u .zero)
private def qAdd (t u : Program) : Program :=
  .plus (.pair (.constant 2) (.pair (.constant 2) (.pair (.constant addIndex) (cpair t u)))) .one
private def qEq (t u : Program) : Program :=
  .plus (.pair (.constant 0) (.pair (.constant 2) (.pair (.constant eqIndex) (cpair t u)))) .one
private def qBVar0 : Program := .plus (.pair .zero .zero) .one
private def qOne : Program := .constant Bootstrapping.Arithmetic.one

private def matrix : Program :=
  qEq (qAdd (qAdd qBVar0 qOne) (pn (.fst .arg))) (pn (.snd .arg))

private theorem matrix_exact (a b : V) : matrix.eval ⟪a,b⟫ = (B a b).val := by
  simp [matrix,qAdd,qEq,qBVar0,qOne,pn_exact,adj,cpair,adjoin_def,qqAdd,qqEQ,qqFunc,qqRel,
    B,SNum,qqBvar]

private def difference : Program := .minus (.minus (.snd .arg) (.fst .arg)) .one

/-- Assumes a < b. The actual witness is b-a-1 and the premise proof is
the literal PA proof of (w+1)+a=b from the verified addition compiler. -/
def ltProof : Program :=
  let t := pn difference
  let d := .call NativeLiteralAddProof.addProof (.pair (.fst .arg) (.plus difference .one))
  .call existentialIntroProgram (.pair matrix (.pair t d))

theorem ltProof_primrec : Primrec (Native.run ltProof) := Native.run_primrec _

theorem ltProof_checked (a b : V) (h : a < b) :
    Proof 0 (ltProof.eval ⟪a,b⟫) (target a b) := by
  let w := (b-a)-1
  have eq₁ : w+1 = b-a := by
    exact tsub_add_cancel_of_le (by
      have h' : a + 1 ≤ b := lt_iff_succ_le.mp h
      exact le_tsub_of_add_le_right (by simpa [add_comm] using h'))
  have eq₂ : w+1+a = b := by rw [eq₁,tsub_add_cancel_of_le h.le]
  have hcalc := NativeLiteralAddProof.addProof_checked (w+1) a
  have hh : substs1 ℒₒᵣ (successorNumeral w) (B a b).val =
      NativeLiteralAddProof.target (w+1) a := by
    change ((B a b).subst ![SNum w]).val = _
    simp [B,SNum,NativeLiteralAddProof.target,eq₂,←successorNumeral_succ]
  have hd : Proof 0 (NativeLiteralAddProof.addProof.eval ⟪a,w+1⟫)
      (substs1 ℒₒᵣ (successorNumeral w) (B a b).val) := hh.symm ▸ hcalc
  have hm : IsSemiformula ℒₒᵣ 1 (B a b).val := by simpa only [Nat.cast_one] using (B a b).isSemiformula
  have hs := existentialIntroProgram_checked hm (successorNumeral_closed w) hd
  simpa only [ltProof,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,pn_exact,difference,Program.eval_minus,Program.eval_one,
    Program.eval_plus,matrix_exact, target,Bootstrapping.Semiformula.val_ex,w] using hs


def ltExternal : Semisentence ℒₒᵣ 2 := “a b. ∃ d, d + 1 + a = b”

theorem target_eq_external (a b : V) :
    target a b = ((⌜ltExternal⌝ : F V 2).subst ![SNum a,SNum b]).val := by
  simp [target,B,ltExternal,Bootstrapping.SemitermVec.q,SNum]

def ltTarget : Program := .plus (.pair (.constant 7) matrix) .one

theorem ltTarget_exact (a b : V) : ltTarget.eval ⟪a,b⟫ = target a b := by
  simp [ltTarget,matrix_exact,target,qqEx]

private def NoLess : Sentence ℒₒᵣ := “∀ a b c, b + c = a → ¬∃ d, d + 1 + a = b”

private theorem paNoLess : (𝗣𝗔 : ArithmeticTheory) ⊢ NoLess := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [NoLess,models_iff]
  intro a b c hc d hd
  have hb : b ≤ a := by rw [←hc,add_comm]; exact le_add_self
  have ha : a < d+1+a := calc
    a < a+1 := lt_add_one _
    _ ≤ d+1+a := by rw [show d+1+a=d+(a+1) by ac_rfl]; exact le_add_self
  exact (not_lt_of_ge hb) (hd ▸ ha)

private def N : F V 3 :=
  let a : Bootstrapping.Semiterm V ℒₒᵣ 3 := Bootstrapping.Semiterm.bvar 2
  let b : Bootstrapping.Semiterm V ℒₒᵣ 3 := Bootstrapping.Semiterm.bvar 1
  let c : Bootstrapping.Semiterm V ℒₒᵣ 3 := Bootstrapping.Semiterm.bvar 0
  let d : Bootstrapping.Semiterm V ℒₒᵣ 4 := Bootstrapping.Semiterm.bvar 0
  (b+c ≐ a) ➝ (∼(∃' (d + 𝕹 (1:V) + a.bShift ≐ b.bShift)))

private theorem noQuote : (⌜NoLess⌝ : V) = (∀' ∀' ∀' (N (V:=V))).val :=
  by simp [NoLess,N,FirstOrder.Sentence.quote_eq,Semiformula.imp_def]

private def noLessProofNat : Nat := ⌜paNoLess.get⌝
private def noLessFormNat : Nat := ⌜NoLess⌝

private def noLessCert : Program :=
  .fst (.call (binderFold 3) (.pair (.pair (.constant noLessProofNat) (.constant noLessFormNat))
    (adj (.fst .arg) (adj (.snd .arg) (adj (.minus (.fst .arg) (.snd .arg)) .zero)))))

set_option maxHeartbeats 1200000 in
private theorem noLessCert_ok (a b : V) (h : b ≤ a) :
    Proof 0 (noLessCert.eval ⟪a,b⟫)
      (neg ℒₒᵣ (NativeLiteralAddProof.target b (a-b)) ^⋎ neg ℒₒᵣ (target a b)) := by
  have hNat : (noLessFormNat : V) = (∀' ∀' ∀' (N (V:=V))).val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) NoLess).trans noQuote
  have hd : Proof 0 (noLessProofNat : V) (∀' ∀' ∀' (N (V:=V))).val := by
    rw [←noQuote,proof_empty]
    simpa only [noLessProofNat,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)] using
      (proof_of_quote_proof (V:=V) paNoLess.get)
  have hp : Prefix 3 (∀' ∀' ∀' (N (V:=V))).val := .succ (.succ (.succ (.zero (N (V:=V)).isSemiformula.isUFormula)))
  simp only [noLessCert,Program.eval_fst,Program.eval_snd,Program.eval_call,Program.eval_pair,
    Program.eval_constant,Program.eval_arg,pi₁_pair,pi₂_pair,adj,Program.eval_plus,
    Program.eval_minus,Program.eval_one,Program.eval_zero,←adjoin_def]
  rw [hNat]
  have h0 := binderFold_checked (0:V) 3 _ _ (?[a,b,a-b]:V) hp hd
  rw [binderFold_three_target] at h0
  have he : b+(a-b)=a := by rw [add_comm,tsub_add_cancel_of_le h]
  have qa := (successorNumeral_closed a).isUTerm
  have qb := (successorNumeral_closed b).isUTerm
  have qc := (successorNumeral_closed (a-b)).isUTerm
  have ht : IsUTerm ℒₒᵣ (qqAdd (successorNumeral b) (successorNumeral (a-b))) := by
    simp [qqAdd,qb,qc]
  have hn := neg_eq ht qa
  have hq : (∼(∃' B a b)).val = neg ℒₒᵣ (target a b) := rfl
  rw [←hq]
  have hB := (B a b).isSemiformula.isUFormula
  have hqq : (∼(∃' B a b)).val = ^∀ (∼(B a b)).val := neg_ex hB
  rw [hqq]
  let d : Bootstrapping.Semiterm V ℒₒᵣ 1 := Bootstrapping.Semiterm.bvar 0
  let lhs : Bootstrapping.Semiterm V ℒₒᵣ 1 := d + 𝕹 (1:V) + (SNum a).bShift
  have hb' : (∼(B a b)).val = (qqNEQ lhs.val ((SNum b).bShift).val : V) :=
    neg_eq lhs.isSemiterm.isUTerm ((SNum b).bShift).isSemiterm.isUTerm
  rw [hb']
  simpa [N,B,SNum,lhs,d,NativeLiteralAddProof.target,Semiformula.imp_def,
    Bootstrapping.SemitermVec.q,he,hn] using h0

def nltProof : Program :=
  let a := Program.fst .arg
  let b := Program.snd .arg
  let c := Program.minus a b
  let p := .call NativeLiteralAddProof.addTarget (.pair c b)
  let q := .call nativeNegProgram (.call ltTarget .arg)
  .call mpProofProgram (.pair p (.pair q (.pair (.call noLessCert .arg)
    (.call NativeLiteralAddProof.addProof (.pair c b)))))

theorem nltProof_primrec : Primrec (Native.run nltProof) := Native.run_primrec _

theorem nltProof_checked (a b : V) (h : b ≤ a) :
    Proof 0 (nltProof.eval ⟪a,b⟫) (neg ℒₒᵣ (target a b)) := by
  have hp : IsFormula ℒₒᵣ (NativeLiteralAddProof.target b (a-b)) := by
    have hb := successorNumeral_closed b
    have hc := successorNumeral_closed (a-b)
    have hd := successorNumeral_closed (b+(a-b))
    simp [NativeLiteralAddProof.target,qqEQ,qqAdd,hb,hc,hd]
  have ht : IsFormula ℒₒᵣ (target a b) := (∃' B a b).isSemiformula
  have hn : nativeNegProgram.eval (target a b) = neg ℒₒᵣ (target a b) :=
    nativeNegCode_exact ht.isUFormula
  have he := mpProofProgram_checked hp ht.neg (noLessCert_ok a b h)
    (NativeLiteralAddProof.addProof_checked b (a-b))
  simpa only [nltProof,Program.eval_call,Program.eval_pair,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,Program.eval_minus,
    NativeLiteralAddProof.addTarget_exact,ltTarget_exact,hn] using he

#print axioms target_eq_external
#print axioms nltProof_primrec
#print axioms nltProof_checked

#print axioms ltProof_primrec
#print axioms ltProof_checked
end
end PropSnd.NumeralRule.NativeLiteralLessProof