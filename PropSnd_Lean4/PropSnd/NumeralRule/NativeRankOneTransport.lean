import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeNegativeBase
import PropSnd.NumeralRule.Interpretation

namespace PropSnd.NumeralRule.NativeRankOneTransport
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Definability PropSnd.Witness
open NamedEncode NativeAbstraction NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1600000

private abbrev N0 : Semisentence ℒₒᵣ 2 := normalFormula (stage namedProvability 0)
private abbrev NT : Semisentence ℒₒᵣ 3 := normalFormula (Internal.terminal namedProvability)
private abbrev NR : Semisentence ℒₒᵣ 2 := normalFormula Internal.inRange

def rawOne : Semisentence ℒₒᵣ 2 :=
  N0 ⋎ (∃' ((NT ⇜ ![#1,#2,#0]) ⋏
     (∀' ((NR ⇜ ![#1,#0]) ➝ (N0 ⇜ ![#2,#0])))))

private theorem quoteSubst (p : Semisentence ℒₒᵣ n) (ts : Fin n → ClosedSemiterm ℒₒᵣ m) :
    (⌜p ⇜ ts⌝ : Bootstrapping.Semiformula V ℒₒᵣ m) =
      (⌜p⌝ : Bootstrapping.Semiformula V ℒₒᵣ n).subst (fun j => ⌜ts j⌝) := by
  simp only [FirstOrder.Sentence.typed_quote_def,FirstOrder.Semiformula.coe_subst_eq_subst_coe,
    FirstOrder.Semiformula.typed_quote_substs]
  rfl

private def VT (K p : V) : Bootstrapping.SemitermVec V ℒₒᵣ 3 1 :=
  ![(SNum K).bShift,(SNum p).bShift,Bootstrapping.Semiterm.bvar 0]

private def VR (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :
    Bootstrapping.SemitermVec V ℒₒᵣ 2 2 := ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0]

private def VQ (K : V) : Bootstrapping.SemitermVec V ℒₒᵣ 2 2 :=
  ![(SNum K).bShift.bShift,Bootstrapping.Semiterm.bvar 0]

private def typedOne (K p : V) : Bootstrapping.Formula V ℒₒᵣ :=
    (⌜N0⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum p] ⋎
    (∃' (((⌜NT⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst (VT K p)) ⋏
    (∀' (((⌜NR⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (VR V)) ➝
       (⌜N0⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (VQ K)))))

private theorem rawOne_subst (K p : V) :
    (⌜rawOne⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum p] = typedOne K p := by
  rw [rawOne]
  simp only [LCWQIsoGödelQuote.or,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,
    LCWQIsoGödelQuote.all,LCWQIsoGödelQuote.imply,quoteSubst,
    Bootstrapping.Semiformula.substs_or,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_and,Bootstrapping.Semiformula.substs_all,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs]
  change _ = typedOne K p
  simp [typedOne,VT,VR,VQ,Bootstrapping.SemitermVec.q,
    Matrix.comp_vecCons',FirstOrder.Semiterm.empty_typed_quote_bvar,
    Fin.succ]

private theorem termCaptured (K p : V) :
    capFormula 0 [1] (encodeFormula
      (qf 3 ![num K,num p,variableTerm 1] (Internal.terminal namedProvability))) =
    ((⌜NT⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst (VT K p)).val := by
  apply encode_qf_captured
  · intro i
    fin_cases i
    · exact Or.inl ⟨K,rfl⟩
    · exact Or.inl ⟨p,rfl⟩
    · exact Or.inr ⟨1,by simp [bname],rfl⟩
  · intro i
    fin_cases i
    · change termBShift ℒₒᵣ (SNum K).val = capTerm 0 [1] (encodeTerm (num K))
      simp [SNum,encode_numeral]
    · change termBShift ℒₒᵣ (SNum p).val = capTerm 0 [1] (encodeTerm (num p))
      simp [SNum,encode_numeral]
    · simp [VT,capTerm,Bootstrapping.Semiterm.bvar]

private theorem rangeCaptured :
    capFormula 0 [0,1] (encodeFormula
      (qf 3 ![variableTerm 1,variableTerm 0] Internal.inRange)) =
    ((⌜NR⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (VR V)).val := by
  apply encode_qf_captured
  · intro i
    fin_cases i
    · exact Or.inr ⟨1,by simp [bname],rfl⟩
    · exact Or.inr ⟨0,by simp [bname],rfl⟩
  · intro i
    fin_cases i <;> simp [VR,capTerm,Bootstrapping.Semiterm.bvar]

private theorem predecessorCaptured (K : V) :
    capFormula 0 [0,1] (encodeFormula (Internal.template namedProvability 0 K)) =
    ((⌜N0⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (VQ K)).val := by
  rw [Internal.template_zero]
  apply encode_qf_captured
  · intro i
    fin_cases i
    · exact Or.inl ⟨K,rfl⟩
    · exact Or.inr ⟨0,by simp [bname],rfl⟩
  · intro i
    fin_cases i
    · change termBShift ℒₒᵣ (termBShift ℒₒᵣ (SNum K).val) = capTerm 0 [0,1] (encodeTerm (num K))
      simp [SNum,encode_numeral]
    · simp [VQ,capTerm,Bootstrapping.Semiterm.bvar]

private theorem capImp (xs : List V) (p q : V) :
    capFormula 0 xs (encodeFormula (imp p q)) =
      neg ℒₒᵣ (capFormula 0 xs (encodeFormula p)) ^⋎ capFormula 0 xs (encodeFormula q) := by
  rw [encode_imp,(encode_signed p).2.2,
    capFormula_or xs (encode_signed p).1.neg (encode_signed q).1,
    capFormula_neg xs (encode_signed p).1]


private def rankOneQuery (K : V) : V :=
  allQ 0 (imp (qf 3 ![variableTerm 1,variableTerm 0] Internal.inRange)
    (Internal.template namedProvability 0 K))

private def rankOneBody (K p : V) : V :=
  Code.and (qf 3 ![num K,num p,variableTerm 1] (Internal.terminal namedProvability)) (rankOneQuery K)

open private cap_all cap_ex encode_or encode_and from PropSnd.NumeralRule.NativeFixedFormulaQuote in
open private closedCritical from PropSnd.NumeralRule.Interpretation in
open private literal_zero from PropSnd.NumeralRule.NativeNegativeBase in
theorem rankOne_native_literal (K p : V) :
    encodeFormula (Internal.atCode namedProvability 1 K p) =
      ((⌜rawOne⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum p]).val := by
  rw [rawOne_subst]
  have he : Internal.atCode namedProvability 1 K p =
      Code.or (Internal.atCode namedProvability 0 K p)
        (exQ 1 (rankOneBody K p)) := by
    change replace 0 (num p) (Internal.template namedProvability 1 K) = _
    have hs := Internal.template_succ namedProvability (0:V) K
    rw [zero_add] at hs
    rw [hs,sub_or,closedCritical]
    rfl
  rw [he,encode_or,literal_zero]
  have h0 := encode_qf_successor 3 ![K,p] (stage namedProvability 0)
  have hv : (fun i => num (![K,p] i)) = ![num K,num p] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h0
  rw [h0]
  change qqOr ((⌜N0⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum p]).val
      (capFormula 0 [] (encodeFormula (exQ 1
        (rankOneBody K p)))) =
    (typedOne K p).val
  rw [cap_ex,rankOneBody,encode_and,capFormula_and _ (encode_signed _).1 (encode_signed _).1,
    termCaptured,rankOneQuery,cap_all,capImp,rangeCaptured,predecessorCaptured]
  rfl

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem evalT (K p m : V) :
    Semiformula.Evalbm V ![m,K,p] (NT ⇜ ![#1,#2,#0]) ↔ Semiformula.Evalbm V ![K,p,m] NT := by
  have e : (fun i => FirstOrder.Semiterm.val (standardModel V) ![m,K,p] Empty.elim
    (![ (#1 : ClosedSemiterm ℒₒᵣ 3), #2, #0] i)) = ![K,p,m] := by
    funext i
    fin_cases i <;> rfl
  change Semiformula.Evalbm V _ _ ↔ _
  simp [e]

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem evalR (K p m u : V) :
    Semiformula.Evalbm V ![u,m,K,p] (NR ⇜ ![#1,#0]) ↔ Semiformula.Evalbm V ![m,u] NR := by
  have e : (fun i => FirstOrder.Semiterm.val (standardModel V) ![u,m,K,p] Empty.elim
    (![ (#1 : ClosedSemiterm ℒₒᵣ 4), #0] i)) = ![m,u] := by
    funext i
    fin_cases i <;> rfl
  simp [e]

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem evalQ (K p m u : V) :
    Semiformula.Evalbm V ![u,m,K,p] (N0 ⇜ ![#2,#0]) ↔ Semiformula.Evalbm V ![K,u] N0 := by
  have e : (fun i => FirstOrder.Semiterm.val (standardModel V) ![u,m,K,p] Empty.elim
    (![ (#2 : ClosedSemiterm ℒₒᵣ 4), #0] i)) = ![K,u] := by
    funext i
    fin_cases i <;> rfl
  simp [e]

open private eval_range eval_terminal from PropSnd.NumeralRule.Interpretation in
theorem rawOne_eval (K p : V) :
    Semiformula.Evalbm V ![K,p] rawOne ↔ Semiformula.Evalbm V ![K,p] (stage namedProvability 1) := by
  rw [eval_stage]
  let P := fun k w : V => Semiformula.Evalbm V ![k,w] namedProvability
  change _ ↔ Level P 1 K p
  have eRaw :
      Semiformula.Evalbm V ![K,p] rawOne ↔
      Level P 0 K p ∨ ∃ m, (Sent p ∧ Sent (allQ 0 m) ∧ P K (imp (allQ 0 m) p)) ∧
        ∀ u, (∃ x, u = replace 0 (num x) m) → Level P 0 K u := by
    simp only [rawOne,LogicalConnective.HomClass.map_or, Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and, Semiformula.eval_all,LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.or_eq,LogicalConnective.Prop.and_eq]
    change (Semiformula.Evalbm V ![K,p] N0 ∨ ∃ m,
      Semiformula.Evalbm V ![m,K,p] (NT ⇜ ![#1,#2,#0]) ∧
      ∀ u, Semiformula.Evalbm V ![u,m,K,p] (NR ⇜ ![#1,#0]) →
        Semiformula.Evalbm V ![u,m,K,p] (N0 ⇜ ![#2,#0])) ↔ _
    simp only [evalT,evalR,evalQ,normalFormula_eval,eval_stage,eval_range,eval_terminal,P]
  rw [eRaw]
  change (_ ∨ _) ↔ (Level P 0 K p ∨ _)
  apply or_congr_right
  constructor
  · rintro ⟨m,⟨hp,hm,ht⟩,hi⟩
    exact ⟨hp,m,hm,fun x => hi _ ⟨x,rfl⟩,ht⟩
  · rintro ⟨hp,m,hm,hi,ht⟩
    exact ⟨m,⟨hp,hm,ht⟩,fun u ⟨x,e⟩ => e.symm ▸ hi x⟩

theorem paRankOneEquiv : (𝗣𝗔 : ArithmeticTheory) ⊢
    ∀' ∀' (normalFormula (stage namedProvability 1) ⭤ rawOne) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' (normalFormula (stage namedProvability 1) ⭤ rawOne))
  simp [normalFormula_eval,rawOne_eval]

/-- Actual ordinary PA proof existence for the equivalence between the
numeric instances of the fixed stage-one formula and the literal
internally generated rank-one formula. This covers arbitrary internal
numeral parameters, but not arbitrary internal ranks. -/
theorem rankOneOrdinaryTransport (K p : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (qqAnd
        (qqOr (neg ℒₒᵣ (encodeFormula (qf 3 ![num K,num p] (stage namedProvability 1))))
          (encodeFormula (Internal.atCode namedProvability 1 K p)))
        (qqOr (neg ℒₒᵣ (encodeFormula (Internal.atCode namedProvability 1 K p)))
          (encodeFormula (qf 3 ![num K,num p] (stage namedProvability 1))))) := by
  let A : Bootstrapping.Semiformula V ℒₒᵣ 2 := ⌜normalFormula (stage namedProvability 1)⌝
  let B : Bootstrapping.Semiformula V ℒₒᵣ 2 := ⌜rawOne⌝
  have hp : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' ∀' (normalFormula (stage namedProvability 1) ⭤ rawOne)⌝ :
        Bootstrapping.Formula V ℒₒᵣ) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜paRankOneEquiv.get⌝,proof_of_quote_proof _⟩
  have hp' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ ∀' ∀' (A ⭤ B) := by simpa [A,B] using hp
  have h := (tprovable_iff_provable (V:=V) (T:=𝗣𝗔) (L:=ℒₒᵣ)).mp
      (TProof.specialize₂! hp' (SNum K) (SNum p))
  have ea := encode_qf_successor 3 ![K,p] (stage namedProvability 1)
  have eNum : (fun i => num (![K,p] i)) = ![num K,num p] := by
    funext i
    fin_cases i <;> rfl
  rw [eNum] at ea
  have ea' : encodeFormula (qf 3 ![num K,num p] (stage namedProvability 1)) =
      (A.subst ![SNum K,SNum p]).val := ea
  rw [ea',rankOne_native_literal]
  simpa [B,LogicalConnective.iff,Bootstrapping.Semiformula.imp_def] using h

private def W0 (K : V) : Bootstrapping.SemitermVec V ℒₒᵣ 2 1 :=
  ![(SNum K).bShift,Bootstrapping.Semiterm.bvar 0]

private def WT (K : V) : Bootstrapping.SemitermVec V ℒₒᵣ 3 2 :=
  ![(SNum K).bShift.bShift,Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0]

private def WR (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :
    Bootstrapping.SemitermVec V ℒₒᵣ 2 3 := ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0]

private def WQ (K : V) : Bootstrapping.SemitermVec V ℒₒᵣ 2 3 :=
  ![(SNum K).bShift.bShift.bShift,Bootstrapping.Semiterm.bvar 0]

private def typedOpenOne (K : V) : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
    (⌜N0⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (W0 K) ⋎
    (∃' (((⌜NT⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst (WT K)) ⋏
    (∀' (((⌜NR⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (WR V)) ➝
       (⌜N0⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (WQ K)))))

private theorem rawOne_open_subst (K : V) :
    (⌜rawOne⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (W0 K) = typedOpenOne K := by
  rw [rawOne]
  simp only [LCWQIsoGödelQuote.or,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,
    LCWQIsoGödelQuote.all,LCWQIsoGödelQuote.imply,quoteSubst,
    Bootstrapping.Semiformula.substs_or,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_and,Bootstrapping.Semiformula.substs_all,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs]
  simp [typedOpenOne,W0,WT,WR,WQ,Bootstrapping.SemitermVec.q,
    Matrix.comp_vecCons',FirstOrder.Semiterm.empty_typed_quote_bvar,Fin.succ]

private theorem openStageHead (K : V) :
    capFormula 0 [0] (encodeFormula (Internal.template namedProvability 0 K)) =
    ((⌜N0⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (W0 K)).val := by
  rw [Internal.template_zero]
  apply encode_qf_captured
  · intro i
    fin_cases i
    · exact Or.inl ⟨K,rfl⟩
    · exact Or.inr ⟨0,by simp [bname],rfl⟩
  · intro i
    fin_cases i
    · change termBShift ℒₒᵣ (SNum K).val = capTerm 0 [0] (encodeTerm (num K))
      simp [SNum,encode_numeral]
    · simp [W0,capTerm,Bootstrapping.Semiterm.bvar]

private theorem openStageTerminal (K : V) :
    capFormula 0 [1,0] (encodeFormula
      (qf 3 ![num K,variableTerm 0,variableTerm 1] (Internal.terminal namedProvability))) =
    ((⌜NT⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst (WT K)).val := by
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
    · simp [WT,capTerm,Bootstrapping.Semiterm.bvar]
    · simp [WT,capTerm,Bootstrapping.Semiterm.bvar]

private theorem openStageRange :
    capFormula 0 [0,1,0] (encodeFormula
      (qf 3 ![variableTerm 1,variableTerm 0] Internal.inRange)) =
    ((⌜NR⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (WR V)).val := by
  apply encode_qf_captured
  · intro i
    fin_cases i
    · exact Or.inr ⟨1,by simp [bname],rfl⟩
    · exact Or.inr ⟨0,by simp [bname],rfl⟩
  · intro i
    fin_cases i <;> simp [WR,capTerm,Bootstrapping.Semiterm.bvar]

private theorem openStageQuery (K : V) :
    capFormula 0 [0,1,0] (encodeFormula (Internal.template namedProvability 0 K)) =
    ((⌜N0⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (WQ K)).val := by
  rw [Internal.template_zero]
  apply encode_qf_captured
  · intro i
    fin_cases i
    · exact Or.inl ⟨K,rfl⟩
    · exact Or.inr ⟨0,by simp [bname],rfl⟩
  · intro i
    fin_cases i
    · change termBShift ℒₒᵣ (termBShift ℒₒᵣ (termBShift ℒₒᵣ (SNum K).val)) =
        capTerm 0 [0,1,0] (encodeTerm (num K))
      simp [SNum,encode_numeral]
    · simp [WQ,capTerm,Bootstrapping.Semiterm.bvar]

open private cap_all cap_ex encode_or encode_and from PropSnd.NumeralRule.NativeFixedFormulaQuote in
theorem rankOne_open_literal (K : V) :
    abstractFree 0 0 (encodeFormula (Internal.template namedProvability 1 K)) =
      ((⌜rawOne⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst (W0 K)).val := by
  rw [rawOne_open_subst]
  have hs := Internal.template_succ namedProvability (0:V) K
  rw [zero_add] at hs
  change capFormula 0 [0] (encodeFormula (Internal.template namedProvability 1 K)) = _
  rw [hs,encode_or,capFormula_or _ (encode_signed _).1 (encode_signed _).1,openStageHead,
    Internal.critical,cap_ex,encode_and,capFormula_and _ (encode_signed _).1 (encode_signed _).1,
    openStageTerminal,cap_all,capImp,openStageRange,openStageQuery]
  rfl

end
end PropSnd.NumeralRule.NativeRankOneTransport
