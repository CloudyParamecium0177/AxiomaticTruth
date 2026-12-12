import TruthLib.SlotDictionaryAuxCheck
import TruthLib.SlotDictionaryInd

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

attribute [local irreducible] bvCertificate concatCertificate concatRow nativeBVMax nativeFormulaBVRow nativeFvarVecCertificate nativeImpCertificate nativeInductionArgs nativeInductionBodyCertificate nativePAInductionCertificate nativeTermBVRow nativeTermBVTable universalIterationCertificate

theorem dnativeBVMax_exact (a0 a1 a2 : V) :
    dnativeBVMax.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] nativeBVMax.val := by
  simp [dnativeBVMax,nativeBVMax,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeBVMax_exact

theorem dnativeFormulaBVRow_exact (a0 a1 a2 a3 : V) :
    dnativeFormulaBVRow.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] nativeFormulaBVRow.val := by
  simp [dnativeFormulaBVRow,nativeFormulaBVRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dmemRel_exact,dnativeBVMax_exact,dqqAllDef_exact,dqqAndDef_exact,dqqExsDef_exact,dqqFalsumDef_exact,dqqNRelDef_exact,dqqOrDef_exact,dqqRelDef_exact,dqqVerumDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeFormulaBVRow_exact

theorem dnativeTermBVRow_exact (a0 a1 a2 : V) :
    dnativeTermBVRow.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] nativeTermBVRow.val := by
  simp [dnativeTermBVRow,nativeTermBVRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dmemRel_exact,dnativeBVMax_exact,dqqBvarDef_exact,dqqFuncDef_exact,dqqFvarDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeTermBVRow_exact

theorem dnativeTermBVTable_exact (a0 : V) :
    dnativeTermBVTable.holds ![a0] ↔ V ⊧/![a0] nativeTermBVTable.val := by
  simp [dnativeTermBVTable,nativeTermBVTable,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dnativeTermBVRow_exact,dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeTermBVTable_exact

theorem dbvCertificate_exact (a0 a1 a2 : V) :
    dbvCertificate.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] bvCertificate.val := by
  simp [dbvCertificate,bvCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dmemRel_exact,dnativeFormulaBVRow_exact,dnativeTermBVTable_exact,dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dbvCertificate_exact

theorem dconcatRow_exact (a0 a1 a2 a3 : V) :
    dconcatRow.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] concatRow.val := by
  simp [dconcatRow,concatRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dmemRel_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dconcatRow_exact

theorem dconcatCertificate_exact (a0 a1 a2 a3 : V) :
    dconcatCertificate.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] concatCertificate.val := by
  simp [dconcatCertificate,concatCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dconcatRow_exact,dmemRel_exact,dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dconcatCertificate_exact

theorem dnativeFvarVecCertificate_exact (a0 a1 a2 a3 : V) :
    dnativeFvarVecCertificate.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] nativeFvarVecCertificate.val := by
  simp [dnativeFvarVecCertificate,nativeFvarVecCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dconcatCertificate_exact,dmemRel_exact,dpairDef_exact,dqqFvarDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeFvarVecCertificate_exact

theorem dnativeImpCertificate_exact (a0 a1 a2 a3 : V) :
    dnativeImpCertificate.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] nativeImpCertificate.val := by
  simp [dnativeImpCertificate,nativeImpCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dnegCertificate_exact,dqqOrDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeImpCertificate_exact

theorem dnativeInductionArgs_exact (a0 a1 a2 : V) :
    dnativeInductionArgs.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] nativeInductionArgs.val := by
  simp [dnativeInductionArgs,nativeInductionArgs,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dqqBvarDef_exact,dqqFuncDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeInductionArgs_exact

theorem duniversalIterationCertificate_exact (a0 a1 a2 a3 : V) :
    duniversalIterationCertificate.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] universalIterationCertificate.val := by
  simp [duniversalIterationCertificate,universalIterationCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dmemRel_exact,dpairDef_exact,dqqAllDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms duniversalIterationCertificate_exact

end TruthLib.RigidityFullReflection.SlotDictionary
