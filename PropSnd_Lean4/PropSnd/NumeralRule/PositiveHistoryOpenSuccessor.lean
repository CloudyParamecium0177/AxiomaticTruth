import PropSnd.NumeralRule.PositiveHistoryPositiveTerminal

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.Definability NativeAbstraction NativeFixedNormalize FoundationFreeNames
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev NT : Semisentence ℒₒᵣ 3 := normalFormula (Internal.terminal vectorNamedProvability)
private abbrev NR : Semisentence ℒₒᵣ 2 := normalFormula Internal.inRange
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

def openTerminal (K : V) : Bootstrapping.Semiformula V ℒₒᵣ 2 :=
  (⌜NT⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![(SNum K).bShift.bShift,#'1,#'0]

def openRange : Bootstrapping.Semiformula V ℒₒᵣ 3 :=
  (⌜NR⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![#'1,#'0]

private theorem openStageTerminal (K : V) :
    capFormula 0 [1,0] (encodeFormula
      (qf 3 ![num K,variableTerm 0,variableTerm 1] (Internal.terminal vectorNamedProvability))) =
    (openTerminal K).val := by
  apply encode_qf_captured
  · intro i
    fin_cases i
    · exact Or.inl ⟨K,rfl⟩
    · exact Or.inr ⟨0,by simp [bname],rfl⟩
    · exact Or.inr ⟨1,by simp [bname],rfl⟩
  · intro i
    fin_cases i
    · change termBShift ℒₒᵣ (termBShift ℒₒᵣ (SNum K).val) =
        capTerm 0 [1,0] (encodeTerm (num K))
      simp [SNum,encode_numeral]
    · simp [capTerm,Bootstrapping.Semiterm.bvar]
    · simp [capTerm,Bootstrapping.Semiterm.bvar]

private theorem openStageRange :
    capFormula 0 [0,1,0] (encodeFormula
      (qf 3 ![variableTerm 1,variableTerm 0] Internal.inRange)) =
    (openRange (V:=V)).val := by
  apply encode_qf_captured
  · intro i
    fin_cases i
    · exact Or.inr ⟨1,by simp [bname],rfl⟩
    · exact Or.inr ⟨0,by simp [bname],rfl⟩
  · intro i
    fin_cases i <;> simp [capTerm,Bootstrapping.Semiterm.bvar]

open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem openStageQuery {P : V} (hp : Only 0 P) :
    capFormula 0 [0,1,0] (encodeFormula P) =
      ((oneMatrix 0 P).subst ![#'0] : Bootstrapping.Semiformula V ℒₒᵣ 3).val := by
  let A := oneMatrix 0 P
  have hA : A.shift = A := oneMatrix_closed hp
  have hs : shift ℒₒᵣ A.val = A.val :=
    congrArg (fun x : Bootstrapping.Semiformula V ℒₒᵣ 1 => x.val) hA
  have hU := A.isSemiformula.isUFormula
  have hf := flag_zero_of_shift_eq hU hs
  simp only [capFormula,zero_add]
  change abstractFree (1+1) 0 (abstractFree 1 1 A.val) = _
  rw [abstractFree_of_flag hU 1 1 hf,abstractFree_of_flag hU 0 (1+1) hf]
  have hAr := A.isSemiformula
  rw [Nat.cast_one] at hAr
  have e : Bootstrapping.subst ℒₒᵣ (^#0 ∷ 0) A.val = A.val :=
    Bootstrapping.subst_eq_self hAr (by simp) (by simp)
  simpa [Bootstrapping.Semiterm.bvar] using e.symm

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
def openSuccessor (K P : V) : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
  oneMatrix 0 P ⋎ (∃' (openTerminal K ⋏ (∀' (openRange ➝ (oneMatrix 0 P).subst ![#'0]))))

open private cap_all cap_ex encode_or encode_and from PropSnd.NumeralRule.NativeFixedFormulaQuote in
open private capImp from PropSnd.NumeralRule.NativeRankOneTransport in
theorem openSuccessor_exact (i K : V) :
    abstractFree 0 0 (encodeFormula (Internal.template vectorNamedProvability (i+1) K)) =
      (openSuccessor K (Internal.template vectorNamedProvability i K)).val := by
  change capFormula 0 [0] (encodeFormula (Internal.template vectorNamedProvability (i+1) K)) = _
  rw [Internal.template_succ,encode_or,capFormula_or _ (encode_signed _).1 (encode_signed _).1,
    Internal.critical,cap_ex,encode_and,capFormula_and _ (encode_signed _).1 (encode_signed _).1,
    openStageTerminal,cap_all,capImp,openStageRange,openStageQuery (Internal.only_template _ _ _)]
  rfl

end
end PropSnd.NumeralRule.PositiveHistory
