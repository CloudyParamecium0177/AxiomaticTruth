import PropSnd.NumeralRule.PositiveHistoryPositiveQuantifier
import PropSnd.NumeralRule.PositiveHistoryPositiveRangeSyntax

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.Definability NativeAbstraction NativeFixedNormalize FoundationFreeNames
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance positiveTerminalDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

private abbrev I : Semisentence ℒₒᵣ 3 := normalFormula instanceGraph
private def chartNative (m : V) : Bootstrapping.Semiformula V ℒₒᵣ 2 :=
  (⌜I⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst
    ![#'0,(SNum m).bShift.bShift,#'1]

private theorem chartNative_shift (m : V) : (chartNative m).shift = chartNative m := by
  let Fstd : SyntacticSemiformula ℒₒᵣ 3 := Rewriting.emb I
  have h : (⌜I⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).shift = ⌜I⌝ := by
    change (⌜Fstd⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).shift = ⌜Fstd⌝
    rw [←FirstOrder.Semiformula.typed_quote_shift (V:=V) Fstd]
    congr 1
    unfold Fstd Rewriting.shift Rewriting.emb
    rw [←TransitiveRewriting.comp_app]
    congr 2
    ext x <;> simp
  have hm : (SNum m).shift = SNum m := by
    apply Bootstrapping.Semiterm.ext
    exact successorNumeral_termShift m
  simp [chartNative,Bootstrapping.Semiformula.shift_substs,h,
    ←Bootstrapping.Semiterm.bShift_shift_comm,hm]

open private capImp from PropSnd.NumeralRule.NativeRankOneTransport in
open private encode_all cap_all from PropSnd.NumeralRule.NativeFixedFormulaQuote in
open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem matrixDouble_native {P : V} (hp : Only 0 P) (m : V) :
    encodeFormula (allQ 1 (positiveInstanceMatrix m P)) =
      ((∀' ∀' (chartNative m ➝ (oneMatrix 0 P).subst ![#'0])) : Bootstrapping.Formula V ℒₒᵣ).val := by
  let A := oneMatrix 0 P
  have hA : A.shift = A := oneMatrix_closed hp
  have hs : shift ℒₒᵣ A.val = A.val :=
    congrArg (fun x : Bootstrapping.Semiformula V ℒₒᵣ 1 => x.val) hA
  have hTail : capFormula 0 [0,1] (encodeFormula P) =
      (A.subst ![(#'0 : Bootstrapping.Semiterm V ℒₒᵣ 2)]).val := by
    simp only [capFormula,zero_add]
    change abstractFree 1 1 A.val = _
    rw [abstractFree_of_flag A.isSemiformula.isUFormula 1 1 (flag_zero_of_shift_eq A.isSemiformula.isUFormula hs)]
    have hAr := A.isSemiformula
    rw [Nat.cast_one] at hAr
    have e : Bootstrapping.subst ℒₒᵣ (^#0 ∷ 0) A.val = A.val :=
      Bootstrapping.subst_eq_self hAr (by simp) (by simp)
    simpa [Bootstrapping.Semiterm.bvar] using e.symm
  let Q := qf 3 ![variableTerm 0,num m,variableTerm 1] instanceGraph
  have hG : capFormula 0 [0,1] (encodeFormula Q) = (chartNative m).val := by
    apply encode_qf_captured
    · intro j
      fin_cases j
      · exact Or.inr ⟨0,by simp [bname],rfl⟩
      · exact Or.inl ⟨m,rfl⟩
      · exact Or.inr ⟨1,by simp [bname],rfl⟩
    · intro j
      fin_cases j
      · simp [capTerm,Bootstrapping.Semiterm.bvar]
      · change termBShift ℒₒᵣ (termBShift ℒₒᵣ (SNum m).val) = capTerm 0 [0,1] (encodeTerm (num m))
        simp [SNum,encode_numeral]
      · simp [capTerm,Bootstrapping.Semiterm.bvar]
  unfold positiveInstanceMatrix
  change encodeFormula (allQ 1 (allQ 0 (imp Q P))) = _
  rw [encode_all,show abstractFree 0 1 (encodeFormula (allQ 0 (imp Q P))) =
    capFormula 0 [1] (encodeFormula (allQ 0 (imp Q P))) from rfl,cap_all,capImp,hG,hTail]
  rfl

open private capImp from PropSnd.NumeralRule.NativeRankOneTransport in
open private encode_all cap_ex from PropSnd.NumeralRule.NativeFixedFormulaQuote in
open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem rangeQuery_native (m P : V) :
    encodeFormula (allQ 0 (imp (qf 3 ![num m,variableTerm 0] Internal.inRange) P)) =
      ((∀' ((∃' ((chartNative m).subst ![#'1,#'0])) ➝ oneMatrix 0 P)) :
        Bootstrapping.Formula V ℒₒᵣ).val := by
  let z : V := bname 3 2
  have hz6 : z < (bname 3 3 : V) := by
    dsimp [z,bname]
    exact_mod_cast (show (3:ℕ)+2 < 3+3 by decide)
  have hz0 : (0:V) ≠ z := by
    have hz : (0:V) < z := by
      dsimp [z,bname]
      positivity
    exact hz.ne
  let a := (![variableTerm 0,num m,variableTerm z] : Fin 3 → V)
  let pos : Bootstrapping.SemitermVec V ℒₒᵣ 3 2 := ![#'1,(SNum m).bShift.bShift,#'0]
  have hG : capFormula 0 [z,0] (encodeFormula (qf 3 a instanceGraph)) =
      ((⌜I⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst pos).val := by
    apply encode_qf_captured
    · intro j
      fin_cases j
      · exact Or.inr ⟨0,by simp [bname],rfl⟩
      · exact Or.inl ⟨m,rfl⟩
      · exact Or.inr ⟨z,hz6,rfl⟩
    · intro j
      fin_cases j
      · simp [pos,a,capTerm,Bootstrapping.Semiterm.bvar,hz0]
      · change termBShift ℒₒᵣ (termBShift ℒₒᵣ (SNum m).val) = capTerm 0 [z,0] (encodeTerm (num m))
        simp [SNum,encode_numeral]
      · simp [pos,a,capTerm,Bootstrapping.Semiterm.bvar]
  have hSwap : (chartNative m).subst ![#'1,#'0] =
      (⌜I⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst pos := by
    simp only [chartNative,Bootstrapping.Semiformula.substs_substs,pos]
    congr 1
    funext j
    fin_cases j
    · change (#'0 : Bootstrapping.Semiterm V ℒₒᵣ 2).subst ![#'1,#'0] = #'1
      simp
    · apply Bootstrapping.Semiterm.ext
      let v : Bootstrapping.SemitermVec V ℒₒᵣ 2 2 := ![#'1,#'0]
      change termSubst ℒₒᵣ v.val
        (termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral m))) =
        termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral m))
      simp only [successorNumeral_termBShift,successorNumeral_termSubst m v.isSemitermVec]
    · change (#'1 : Bootstrapping.Semiterm V ℒₒᵣ 2).subst ![#'1,#'0] = #'0
      simp
  rw [literal_inRange_split]
  rw [encode_all]
  change qqAll (capFormula 0 [0] (encodeFormula (imp (exQ z (qf 3 a instanceGraph)) P))) = _
  rw [capImp,cap_ex,hG,hSwap]
  rfl

open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem positiveTerminal_range_native (m P : V) (hp : Only 0 P) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula
      (imp (allQ 1 (positiveInstanceMatrix m P))
        (allQ 0 (imp (qf 3 ![num m,variableTerm 0] Internal.inRange) P)))) := by
  have h := positiveNative_range_terminal (chartNative m) (oneMatrix 0 P)
    (chartNative_shift m) (oneMatrix_closed hp)
  have hPA := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp h
  rw [encode_imp,(encode_signed _).2.2,matrixDouble_native hp,rangeQuery_native]
  exact hPA

end
end PropSnd.NumeralRule.PositiveHistory
