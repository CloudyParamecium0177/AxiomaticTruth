import PropSnd.NumeralRule.NativeLobOpaqueDiagonal
import PropSnd.NumeralRule.NativeLobDiagonalProof
import PropSnd.NumeralRule.NativeProofNumeralSpecialize

namespace PropSnd.NumeralRule.NativeLobOpaqueDiagonal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.Definability NamedEncode NativeAbstraction NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 950000
set_option maxRecDepth 2600

open private openCode open_inst open_imp encode_imp_eq from PropSnd.NumeralRule.NativeLobDiagonalProof
open private cap_ex encode_and encode_eqn from PropSnd.NumeralRule.NativeFixedFormulaQuote
open private Fquote from PropSnd.NumeralRule.NativeFixedFormulaQuote

attribute [local irreducible] opaqueGraph

private theorem cap_slots :
    capTerm 0 ([2,1,0] : List V) (^&0 : V) = ^#2 ∧
    capTerm 0 ([2,1,0] : List V) (^&1 : V) = ^#1 ∧
    capTerm 0 ([2,1,0] : List V) (^&2 : V) = ^#0 := by
  have h01 : (0:V) ≠ 1 := by simp
  have h02 : (0:V) ≠ 2 := by exact_mod_cast (by decide : (0:Nat) ≠ 2)
  have h12 : (1:V) ≠ 2 := by exact_mod_cast (by decide : (1:Nat) ≠ 2)
  simp [capTerm,absTerm_fvar,h01,h02,h12,one_add_one_eq_two]


def graphSwapped : Bootstrapping.Semiformula V ℒₒᵣ 3 :=
  (Fquote opaqueGraph).subst
    ![Bootstrapping.Semiterm.bvar 2,Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0]

theorem opaqueGraph_capture :
    capFormula 0 ([2,1,0] : List V) (encodeFormula (opaqueGuardCode : V)) =
      (graphSwapped (V:=V)).val := by
  let ts : Bootstrapping.SemitermVec V ℒₒᵣ 3 3 :=
    ![Bootstrapping.Semiterm.bvar 2,Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0]
  have H := encode_qf_captured 4 opaqueGraph
    (![variableTerm 0,variableTerm 1,variableTerm 2] : Fin 3 → V) ([2,1,0] : List V) ts
    (by intro j; fin_cases j
        · exact Or.inr ⟨0,by exact_mod_cast (by decide : (0:Nat)<4+3),rfl⟩
        · exact Or.inr ⟨1,by exact_mod_cast (by decide : (1:Nat)<4+3),rfl⟩
        · exact Or.inr ⟨2,by exact_mod_cast (by decide : (2:Nat)<4+3),rfl⟩)
    (by intro j; fin_cases j
        · simpa [ts,Bootstrapping.Semiterm.bvar] using (cap_slots (V:=V)).1.symm
        · simpa [ts,Bootstrapping.Semiterm.bvar] using (cap_slots (V:=V)).2.1.symm
        · simpa [ts,Bootstrapping.Semiterm.bvar] using (cap_slots (V:=V)).2.2.symm)
  rw [opaqueGuardCode,H]
  rfl

def literalGuardF (g b : V) : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
  ∃' (((Bootstrapping.Semiterm.bvar 0) ≐ (SNum g).bShift.bShift) ⋏
    (∃' (((Bootstrapping.Semiterm.bvar 0) ≐ (SNum b).bShift.bShift.bShift) ⋏ graphSwapped)))

theorem literalGuard_exact (b : V) :
    openCode (opaqueGuard (opaqueGuardCode : V) b) = literalGuardF (opaqueGuardCode : V) b := by
  apply Bootstrapping.Semiformula.ext
  change capFormula 0 [0] (encodeFormula (opaqueGuard (opaqueGuardCode : V) b)) = _
  rw [opaqueGuard,cap_ex]
  repeat' first | rw [cap_ex] | rw [encode_and] | rw [capFormula_and _ (encode_signed _).1 (encode_signed _).1]
  repeat' first | rw [encode_eqn] | rw [capFormula_eq _ (encodeTerm_arity _ _) (encodeTerm_arity _ _)]
  have h01 : (0:V) ≠ 1 := by simp
  have E : capTerm 0 ([1,0] : List V) (^&1 : V) = ^#0 := by
    simp [capTerm,absTerm_fvar]
  simp only [encode_variableTerm,encode_numeral,capTerm_num,opaqueGraph_capture,
    E,(cap_slots (V:=V)).2.2]
  simp [literalGuardF,SNum,Bootstrapping.Semiterm.bvar,successorNumeral_termBShift]

theorem opaqueDiag_native_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (∀' (literalGuardF (opaqueGuardCode : V) (Internal.template base i K) ➝
      openCode (Code.neg (Internal.template base i K))) : Bootstrapping.Formula V ℒₒᵣ).val =
        encodeFormula (opaqueDiag base i K) := by
  rw [←literalGuard_exact,←open_imp,opaqueDiag,opaqueWrap]
  simp [encodeFormula,formulaPair_allQ,openCode]

theorem opaquePayload_native_exact (base : Semisentence ℒₒᵣ 2) (i K d : V) :
    ((openCode (Code.neg (Internal.template base i K))).subst ![SNum d]).val =
      encodeFormula (Code.neg (Internal.atCode base i K d)) := by
  rw [open_inst,Code.sub_neg]
  rfl

end
end PropSnd.NumeralRule.NativeLobOpaqueDiagonal
