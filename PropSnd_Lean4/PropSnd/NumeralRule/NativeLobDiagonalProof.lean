import PropSnd.Definability.SuccessorNumeralCompat
import PropSnd.NumeralRule.NativeLobDiagonalSpecialization
import PropSnd.NumeralRule.NativeLobDiagonalCollapse

namespace PropSnd.NumeralRule.NativeLobDiagonalProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Definability PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode NativeAbstraction
open NativeFixedNormalize NativeLobDiagonalSyntax NativeLobDiagonalGraph NativeLobDiagonalSpecialization
open scoped LO.FirstOrder.Arithmetic
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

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

private theorem literalGuardOpen (p : V) :
    openCode (qf 3 ![variableTerm 0,num p] diagGuard) = normalizedGuard p := by
  apply Bootstrapping.Semiformula.ext
  change capFormula 0 [0] (encodeFormula (qf 3 ![variableTerm 0,num p] diagGuard)) = (normalizedGuard p).val
  apply encode_qf_captured
  · intro j
    fin_cases j
    · exact Or.inr ⟨0,by simp [bname],rfl⟩
    · exact Or.inl ⟨p,rfl⟩
  · intro j
    fin_cases j
    · simp [capTerm,Bootstrapping.Semiterm.bvar]
    · change termBShift ℒₒᵣ (SNum p).val = capTerm 0 [0] (encodeTerm (num p))
      simp [SNum,encode_numeral]

private theorem literalGuardOnValue (p d : V) (ep : d = replace 2 (num p) p) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (normalizedGuard p).subst ![SNum d] := by
  apply (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mpr
  have hslot : ∀ m : ℕ, (0 : V) ≠ (bname 3 m : V) := by
    intro m
    exact_mod_cast (by omega : (0:ℕ) ≠ 3 + m)
  rw [←literalGuardOpen p,open_inst,replace_qf_slot 3 hslot]
  have e : (fun j => replaceTerm 0 (num d) (![variableTerm 0,num p] j)) = ![num d,num p] := by
    funext j
    fin_cases j <;> simp
  rw [e]
  exact diagGuard_native p d ep

open private encode_and from PropSnd.NumeralRule.NativeFixedFormulaQuote in
theorem diagonal_internal (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula
      (iffCode (diagSentence base i K) (Code.neg (Internal.atCode base i K (diagSentence base i K))))) := by
  let p := diagBody base i K
  let d := diagSentence base i K
  let A := openCode (Code.neg (Internal.template base i K))
  let G := normalizedGuard p
  have ht : (SNum d).shift = SNum d := by
    apply Bootstrapping.Semiterm.ext
    simp [SNum]
  have ep : d = replace 2 (num p) p := rfl
  have eG := literalGuardOpen p
  have hg := literalGuardOnValue p d ep
  have hF := NativeLobDiagonalCollapse.collapse G A (SNum d) ht hg
    (diagGuard_functional_instance p d ep)
  have eq_l : (∀' (G ➝ A) : Bootstrapping.Formula V ℒₒᵣ).val = encodeFormula d := by
    change (∀' ((normalizedGuard p) ➝ openCode (Code.neg (Internal.template base i K))) :
      Bootstrapping.Formula V ℒₒᵣ).val = encodeFormula (diagSentence base i K)
    rw [diagSentence,diagBody_replace,←eG,←open_imp]
    simp [encodeFormula,formulaPair_allQ,openCode,p]
  have eq_r : (A.subst ![SNum d]).val = encodeFormula (Code.neg (Internal.atCode base i K d)) := by
    change ((openCode (Code.neg (Internal.template base i K))).subst ![SNum d]).val =
      encodeFormula (Code.neg (Internal.atCode base i K d))
    rw [open_inst,Code.sub_neg]
    rfl
  have hp := (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mp hF
  change (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Code.and (imp d (Code.neg (Internal.atCode base i K d))) (imp (Code.neg (Internal.atCode base i K d)) d)))
  rw [encode_and,encode_imp_eq,encode_imp_eq]
  change (𝗣𝗔 : ArithmeticTheory).Provable
      (Bootstrapping.iff ℒₒᵣ
        (∀' (G ➝ A) : Bootstrapping.Formula V ℒₒᵣ).val
        (A.subst ![SNum d]).val) at hp
  rw [eq_l,eq_r] at hp
  exact hp

end
end PropSnd.NumeralRule.NativeLobDiagonalProof
