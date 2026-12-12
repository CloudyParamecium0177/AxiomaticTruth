import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeNegativeBase
import PropSnd.NumeralRule.NativeInRangeCertificate
import Foundation.Meta.ClProver

/-! Native arithmetic proof certificate for the missing-numeral-premise
branch, with the actual quantified range test. -/
namespace PropSnd.NumeralRule.NativeNegativeQuery
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode NativeAbstraction
open NativeFixedNormalize NativeInRangeCertificate
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000

def rangeBody (m : V) : V := qf 3 ![num m,variableTerm 0] Internal.inRange

def literalQuery (m φ : V) : V := allQ 0 (imp (rangeBody m) φ)

private theorem range_body_instance (m u : V) :
    replace 0 (num u) (rangeBody m) = qf 3 ![num m,num u] Internal.inRange := by
  rw [rangeBody,replace_qf_slot]
  · congr 1
    funext i
    fin_cases i <;> simp
  · intro n
    exact_mod_cast (by omega : (0:ℕ) ≠ 3 + n)

private theorem encode_neg (p : V) :
    encodeFormula (Code.neg p) = neg ℒₒᵣ (encodeFormula p) := by
  rw [←(encode_signed p).2.2]
  simp [encodeFormula,formulaPair_neg]

private theorem encode_imp_eq (p q : V) :
    encodeFormula (imp p q) = neg ℒₒᵣ (encodeFormula p) ^⋎ encodeFormula q := by
  rw [encode_imp,(encode_signed p).2.2]

private def openCode (p : V) : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
  ⟨abstractFree 0 0 (encodeFormula p),by simpa using abstractFree_arity (0:V) (encode_signed p).1⟩

private theorem open_inst (p u : V) :
    ((openCode p).subst ![SNum u]).val = encodeFormula (replace 0 (num u) p) := by
  exact instantiate_encodeFormula 0 u p

private theorem open_imp (p q : V) :
    openCode (imp p q) = (openCode p ➝ openCode q) := by
  apply Bootstrapping.Semiformula.ext
  change abstractFree 0 0 (encodeFormula (imp p q)) =
    neg ℒₒᵣ (abstractFree 0 0 (encodeFormula p)) ^⋎ abstractFree 0 0 (encodeFormula q)
  rw [encode_imp_eq,abstractFree_or 0 0 (encode_signed p).1.neg.isUFormula (encode_signed q).1.isUFormula,
    abstractFree_neg _ (encode_signed p).1]

private theorem query_encode (m φ : V) :
    encodeFormula (literalQuery m φ) = ((∀' (openCode (rangeBody m) ➝ openCode φ)) :
      Bootstrapping.Semiformula V ℒₒᵣ 0).val := by
  rw [←open_imp]
  simp [literalQuery,encodeFormula,formulaPair_allQ,openCode]

/-- At the exact literal arithmetic codes, an actual missing range
instance refutes the universally quantified range condition. No appeal
to satisfaction of a nonstandard formula in the ambient model is used. -/
theorem negative_query_native (m φ u x : V) (h : u = replace 0 (num x) m) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (encodeFormula (imp (Code.neg (replace 0 (num u) φ)) (Code.neg (literalQuery m φ)))) := by
  classical
  let F := openCode (rangeBody m)
  let P := openCode φ
  let Q : Bootstrapping.Formula V ℒₒᵣ := ∀' (F ➝ P)
  let t := SNum u
  have eF : (F.subst ![t]).val = encodeFormula (qf 3 ![num m,num u] Internal.inRange) := by
    rw [←range_body_instance]
    exact open_inst _ _
  have hg : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ F.subst ![t] := by
    apply (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mpr
    rw [eF]
    exact range_native_instance m u x h
  have hs₁ : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢! Q ➝ (F ➝ P).subst ![t] :=
    TProof.specializeWithCtxAux (C_id Q) t
  have hs₂ : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ Q ➝ F.subst ![t] ➝ P.subst ![t] := by
    simpa using Nonempty.intro hs₁
  have hr : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ ∼(P.subst ![t]) ➝ ∼Q := by
    cl_prover [hg,hs₂]
  have hp := (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mp hr
  have heP : (P.subst ![t]).val = encodeFormula (replace 0 (num u) φ) := open_inst φ u
  have heQ : Q.val = encodeFormula (literalQuery m φ) := (query_encode m φ).symm
  rw [encode_imp_eq,encode_neg,encode_neg,(encode_signed _).1.isUFormula.neg_neg,←heP,←heQ]
  simpa [Bootstrapping.Semiformula.imp_def] using hp

end
end PropSnd.NumeralRule.NativeNegativeQuery
