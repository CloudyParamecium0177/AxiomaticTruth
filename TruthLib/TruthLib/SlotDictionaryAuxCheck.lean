import TruthLib.SlotDictionarySubstCheck
import TruthLib.SlotDictionaryAux

namespace TruthLib.RigidityFullReflection.SlotDictionary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open RigidityCompactStages

attribute [local irreducible] nativeNumeralAddOne nativeNumeralCertificate nativeNumeralParamStep nativeNumeralRow nativePaddingCertificate nativePaddingOneAnd nativePaddingRow nativeSingleNumeralSubst numParamBounded stageOutputs stagePairOut

theorem dnativeNumeralAddOne_exact (a0 a1 : V) :
    dnativeNumeralAddOne.holds ![a0,a1] ↔ V ⊧/![a0,a1] nativeNumeralAddOne.val := by
  simp [dnativeNumeralAddOne,nativeNumeralAddOne,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dqqFuncDef_exact,show Arithmetic.zero = 7 by rfl,show Arithmetic.one = 19 by rfl,show addIndex = 0 by rfl,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeNumeralAddOne_exact

theorem dnativeNumeralRow_exact (a0 a1 a2 : V) :
    dnativeNumeralRow.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] nativeNumeralRow.val := by
  simp [dnativeNumeralRow,nativeNumeralRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dmemRel_exact,dnativeNumeralAddOne_exact,show Arithmetic.zero = 7 by rfl,show Arithmetic.one = 19 by rfl,show addIndex = 0 by rfl,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeNumeralRow_exact

theorem dnativeNumeralCertificate_exact (a0 a1 a2 : V) :
    dnativeNumeralCertificate.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] nativeNumeralCertificate.val := by
  simp [dnativeNumeralCertificate,nativeNumeralCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dmemRel_exact,dnativeNumeralRow_exact,dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeNumeralCertificate_exact

theorem dnativeSingleNumeralSubst_exact (a0 a1 a2 a3 a4 a5 : V) :
    dnativeSingleNumeralSubst.holds ![a0,a1,a2,a3,a4,a5] ↔ V ⊧/![a0,a1,a2,a3,a4,a5] nativeSingleNumeralSubst.val := by
  simp [dnativeSingleNumeralSubst,nativeSingleNumeralSubst,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dnativeNumeralCertificate_exact,dsubstCertificate_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeSingleNumeralSubst_exact

theorem dnativePaddingOneAnd_exact (a0 a1 : V) :
    dnativePaddingOneAnd.holds ![a0,a1] ↔ V ⊧/![a0,a1] nativePaddingOneAnd.val := by
  simp [dnativePaddingOneAnd,nativePaddingOneAnd,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dqqAndDef_exact,dqqVerumDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativePaddingOneAnd_exact

theorem dnativePaddingRow_exact (a0 a1 a2 : V) :
    dnativePaddingRow.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] nativePaddingRow.val := by
  simp [dnativePaddingRow,nativePaddingRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dmemRel_exact,dnativePaddingOneAnd_exact,dqqVerumDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativePaddingRow_exact

theorem dnativePaddingCertificate_exact (a0 a1 a2 : V) :
    dnativePaddingCertificate.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] nativePaddingCertificate.val := by
  simp [dnativePaddingCertificate,nativePaddingCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dmemRel_exact,dnativePaddingRow_exact,dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativePaddingCertificate_exact

theorem dnativeNumeralParamStep_exact (a0 a1 a2 a3 a4 a5 : V) :
    dnativeNumeralParamStep.holds ![a0,a1,a2,a3,a4,a5] ↔ V ⊧/![a0,a1,a2,a3,a4,a5] nativeNumeralParamStep.val := by
  simp [dnativeNumeralParamStep,nativeNumeralParamStep,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dnativeNumeralCertificate_exact,dqqBvarDef_exact,dsubstCertificate_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeNumeralParamStep_exact

theorem dnumParamBounded_exact (a0 a1 a2 a3 : V) :
    dnumParamBounded.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] numParamBounded.val := by
  simp [dnumParamBounded,numParamBounded,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dnativeNumeralParamStep_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnumParamBounded_exact

theorem dstagePairOut_exact (a0 a1 a2 a3 a4 : V) :
    dstagePairOut.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] stagePairOut.val := by
  simp [dstagePairOut,stagePairOut,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,dqqOrDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dstagePairOut_exact

theorem dstageOutputs_exact (a0 a1 a2 a3 a4 a5 a6 : V) :
    dstageOutputs.holds ![a0,a1,a2,a3,a4,a5,a6] ↔ V ⊧/![a0,a1,a2,a3,a4,a5,a6] stageOutputs.val := by
  simp [dstageOutputs,stageOutputs,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dnumParamBounded_exact,dstagePairOut_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dstageOutputs_exact

end TruthLib.RigidityFullReflection.SlotDictionary
