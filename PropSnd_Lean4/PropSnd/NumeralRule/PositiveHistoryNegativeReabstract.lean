import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.WitnessTupleClosing
import PropSnd.NumeralRule.NativeLobDiagonalCollapse
import PropSnd.NumeralRule.NativeFixedNormalizeInstance

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.Definability NativeAbstraction NativeFixedNormalize FoundationFreeNames
open scoped LO.FirstOrder.Arithmetic

noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000
set_option maxRecDepth 2500
local instance negativeReabstractDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)

open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend
open private encode_eqn from PropSnd.NumeralRule.NativeFixedFormulaQuote
open private absTerms_pair from PropSnd.NumeralRule.NamedTermInstantiate

def rejectReabstract (B : V) : V :=
  allQ 1 (imp (eqn (variableTerm 0) (variableTerm 1)) B)

theorem rejectReabstract_only {B : V} (hB : Only 1 B) : Only 0 (rejectReabstract B) := by
  intro x r hx
  unfold rejectReabstract
  rw [sub_allQ]
  by_cases hx1 : (1:V) = x
  · simp [hx1]
  · simp [hx1,Ne.symm hx,sub_imp,sub_eqn,sub_variableTerm,hB x r (Ne.symm hx1)]

theorem rejectReabstract_instance {B : V} (hB : Only 1 B) (m : V) :
    replace 0 (num m) (rejectReabstract B) =
      allQ 1 (imp (eqn (num m) (variableTerm 1)) B) := by
  unfold rejectReabstract
  simp [sub_allQ,sub_imp,sub_eqn,sub_variableTerm,hB _ _ (_root_.zero_ne_one : (0:V) ≠ 1)]

private theorem absOpenImp (x p q : V) :
    abstractFree 0 x (encodeFormula (imp p q)) =
      Bootstrapping.neg ℒₒᵣ (abstractFree 0 x (encodeFormula p)) ^⋎
        abstractFree 0 x (encodeFormula q) := by
  rw [encode_imp,(encode_signed p).2.2]
  rw [abstractFree_or _ _ (encode_signed p).1.neg.isUFormula (encode_signed q).1.isUFormula,
    abstractFree_neg _ (encode_signed p).1]

private theorem nativeGroundEncoding {B : V} (hB : Only 1 B) (m : V) :
    encodeFormula (replace 0 (num m) (rejectReabstract B)) =
      ((∀' (((SNum m).bShift ≐ #'0) ➝ oneMatrix 1 B)) :
        Bootstrapping.Semiformula V ℒₒᵣ 0).val := by
  rw [rejectReabstract_instance hB,show encodeFormula (allQ 1 (imp (eqn (num m) (variableTerm 1)) B)) =
    qqAll (abstractFree 0 1 (encodeFormula (imp (eqn (num m) (variableTerm 1)) B))) by
      simp [encodeFormula,formulaPair_allQ],absOpenImp]
  rw [encode_eqn,qqEQ,abstractFree_rel _ _ LOR_rel_eqIndex (by simp [(encodeTerm_arity 0 (num m)).isUTerm])]
  rw [absTerms_pair 0 1 (encodeTerm (num m)) (encodeTerm (variableTerm 1))
    (encodeTerm_arity (0:V) _).isUTerm (encodeTerm_arity (0:V) _).isUTerm]
  simp [absTerm_fvar,encode_numeral,abstraction_successorNumeral,
    successorNumeral_termBShift,SNum,oneMatrix,Bootstrapping.Semiformula.imp_def,
    Bootstrapping.Semiterm.bvar ]
  exact neg_rel LOR_rel_eqIndex (by simp [(successorNumeral_closed m).isUTerm])

/-- Ground instances of the variable-zero wrapper follow from the literal
name-one instances by actual PA equality substitution in arbitrary internal B. -/
theorem vector_reabstract_ground {k B : V} (hB : Only 1 B) (m : V) :
    VBase k (imp (replace 1 (num m) B) (replace 0 (num m) (rejectReabstract B))) := by
  classical
  let A := oneMatrix 1 B
  let t : Bootstrapping.Term V ℒₒᵣ := SNum m
  let x : Bootstrapping.Term V ℒₒᵣ := &'0
  let G : Bootstrapping.Semiformula V ℒₒᵣ 1 := t.bShift ≐ #'0
  have ht : t.shift = t := by
    apply Bootstrapping.Semiterm.ext
    simp [t,SNum]
  have sub : 𝓣 ⊢ (t ≐ x) ➝ (A.subst ![t]).shift ➝ A.free := by
    simpa [Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,ht,x]
      using Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) A.shift t x
  have freeG : G.free = (t ≐ x) := by
    simp [G,Bootstrapping.Semiformula.free,←Bootstrapping.Semiterm.bShift_shift_comm,ht,x]
  have hAux : 𝓣 ⊢ (A.subst ![t]).shift ➝ (G ➝ A).free := by
    rw [show (G ➝ A).free = (G.free ➝ A.free) from by simp [Bootstrapping.Semiformula.free]]
    rw [freeG]
    cl_prover [sub]
  have hPA : 𝓣 ⊢ A.subst ![t] ➝ ∀' (G ➝ A) := ⟨TProof.generalizeAux hAux.get⟩
  have eA : (A.subst ![t]).val = encodeFormula (replace 1 (num m) B) :=
    instantiate_encodeFormula 1 m B
  have ec := nativeGroundEncoding hB m
  have h := (tprovable_iff_provable (T:=(𝗣𝗔 : ArithmeticTheory))).mp hPA
  have he : encodeFormula (imp (replace 1 (num m) B) (replace 0 (num m) (rejectReabstract B))) =
      (A.subst ![t] ➝ ∀' (G ➝ A)).val := by
    rw [encode_imp,(encode_signed _).2.2,←eA,ec]
    rfl
  apply (vector_base_iff _ _).mpr
  rw [he]
  obtain ⟨d,hd⟩ := h
  exact ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩


private def nativeGuardBody (A : Bootstrapping.Semiformula V ℒₒᵣ 1) :
    Bootstrapping.Semiformula V ℒₒᵣ 2 :=
  (#'1 ≐ #'0) ➝ A.subst ![#'0]

private theorem nativeGuardTerminal {A : Bootstrapping.Semiformula V ℒₒᵣ 1} (ha : A.shift = A) :
    𝓣 ⊢ (∀' ∀' nativeGuardBody A) ➝ ∀' A := by
  classical
  letI : (𝗘𝗤 : ArithmeticTheory) ⪯ 𝗣𝗔 :=
    Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  let Q : Bootstrapping.Semiformula V ℒₒᵣ 1 := ∀' nativeGuardBody A
  let C : Bootstrapping.Formula V ℒₒᵣ := ∀' Q
  let x : Bootstrapping.Term V ℒₒᵣ := &'0
  let G : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
    (nativeGuardBody A).subst ![#'0,x.bShift]
  have hC : C.shift = C := by
    simp [C,Q,nativeGuardBody,Bootstrapping.Semiformula.shift_substs,ha]
  have hT : Q.subst ![x] = ∀' G := by
    simp [Q,G,Bootstrapping.Semiformula.substs_all,Bootstrapping.SemitermVec.q]
  have h1 := TProof.specializeWithCtxAux (T:=𝓣) (C_id C) x
  rw [hT] at h1
  have h2 := TProof.specializeWithCtxAux (T:=𝓣) h1 x
  have eG : G.subst ![x] = (x ≐ x) ➝ A.subst ![x] := by
    simp [G,nativeGuardBody,Bootstrapping.Semiformula.substs_substs]
  rw [eG] at h2
  have h3 : 𝓣 ⊢ C ➝ A.subst ![x] := by
    have hf : 𝓣 ⊢ (x ≐ x) := eq_refl 𝗣𝗔 x
    exact ⟨deduct' ((of h2 ⨀ FiniteContext.id) ⨀ of hf.get)⟩
  have fr : A.free = A.subst ![x] := by simp [Bootstrapping.Semiformula.free,ha,x]
  have h4 : 𝓣 ⊢ C.shift ➝ A.free := by simpa only [hC,fr] using h3
  exact ⟨TProof.generalizeAux h4.get⟩

private theorem nativeGuardEncoding {B : V} (hB : Only 1 B) :
    encodeFormula (allQ 0 (rejectReabstract B)) =
    ((∀' ∀' nativeGuardBody (oneMatrix 1 B)) : Bootstrapping.Formula V ℒₒᵣ).val := by
  let A := oneMatrix 1 B
  have hm := oneMatrix_closed hB
  have hs : shift ℒₒᵣ A.val = A.val :=
    congrArg (fun x : Bootstrapping.Semiformula V ℒₒᵣ 1 => x.val) hm
  have hcTail : abstractFree 1 0 A.val =
    (A.subst ![(#'0 : Bootstrapping.Semiterm V ℒₒᵣ 2)]).val := by
    rw [abstractFree_of_flag A.isSemiformula.isUFormula 0 1 (flag_zero_of_shift_eq A.isSemiformula.isUFormula hs)]
    have hA := A.isSemiformula
    rw [Nat.cast_one] at hA
    have e : Bootstrapping.subst ℒₒᵣ (^#0 ∷ 0) A.val = A.val :=
      Bootstrapping.subst_eq_self hA (by simp) (by simp)
    simpa [Bootstrapping.Semiterm.bvar] using e.symm
  let P := imp (eqn (variableTerm (0:V)) (variableTerm 1)) B
  have eqB : encodeFormula (rejectReabstract B) = qqAll (abstractFree 0 1 (encodeFormula P)) := by
    simp [P,rejectReabstract,encodeFormula,formulaPair_allQ]
  have hP : IsUFormula ℒₒᵣ (abstractFree 0 1 (encodeFormula P)) :=
    (abstractFree_arity 1 (encode_signed P).1).isUFormula
  have hE : encodeFormula (allQ 0 (rejectReabstract B)) =
      qqAll (abstractFree 0 0 (encodeFormula (rejectReabstract B))) := by
    simp [encodeFormula,formulaPair_allQ]
  rw [hE,eqB,abstractFree_all _ _ hP]
  change qqAll (qqAll (capFormula 0 [1,0] (encodeFormula P))) = _
  have hG := encode_signed (eqn (variableTerm (0:V)) (variableTerm 1))
  have hb' := (encode_signed B).1
  simp only [P]
  rw [encode_imp,(hG.2.2),capFormula_or _ hG.1.neg hb',
    capFormula_neg _ hG.1,encode_eqn,capFormula_eq _ (encodeTerm_arity (0:V) _) (encodeTerm_arity (0:V) _)]
  have hCap : capFormula (0:V) [1,0] (encodeFormula B) =
      (A.subst ![(#'0 : Bootstrapping.Semiterm V ℒₒᵣ 2)]).val := by
    simpa only [capFormula,zero_add,A,oneMatrix] using hcTail
  simp only [hCap,encode_variableTerm,capTerm,absTerm_fvar,if_neg (_root_.zero_ne_one : (0:V) ≠ 1),zero_add]
  simp [nativeGuardBody,Bootstrapping.Semiformula.imp_def,Bootstrapping.Semiterm.bvar,A]
  exact neg_rel LOR_rel_eqIndex (by simp)


/-- Actual nonstandard-matrix terminal transport without alpha renaming.
This certificate changes the binder by using the equality guard. -/
theorem vector_reabstract_terminal {k B : V} (hB : Only 1 B) :
    VBase k (imp (allQ 0 (rejectReabstract B)) (allQ 1 B)) := by
  let M := oneMatrix 1 B
  have H := nativeGuardTerminal (oneMatrix_closed hB)
  have hN := (tprovable_iff_provable (T:=(𝗣𝗔 : ArithmeticTheory))).mp H
  have e1 := nativeGuardEncoding hB
  have e2 : encodeFormula (allQ 1 B) = (∀' M).val := by
    simp [M,oneMatrix,encodeFormula,formulaPair_allQ]
  have eq : encodeFormula (imp (allQ 0 (rejectReabstract B)) (allQ 1 B)) =
      ((∀' ∀' nativeGuardBody M) ➝ ∀' M).val := by
    rw [encode_imp,(encode_signed _).2.2,e1,e2]
    rfl
  apply (vector_base_iff _ _).mpr
  rw [eq]
  obtain ⟨d,hd⟩ := hN
  exact ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩

end
end PropSnd.NumeralRule.PositiveHistory
