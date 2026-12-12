import TruthLib.SlotDictionaryShiftCheck
import TruthLib.SlotDictionarySubst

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

attribute [local irreducible] binderLiftCertificate lookupCertificate lookupRow nativeFreeCertificate nativeSingleTermSubst substCertificate substRow substRowAtom substRowBinary substRowBinder substRowConstant termChartReady termOpRow vectorCertificate

theorem dlookupRow_exact (a0 a1 a2 a3 : V) :
    dlookupRow.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] lookupRow.val := by
  simp [dlookupRow,lookupRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dmemRel₃_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dlookupRow_exact

theorem dlookupCertificate_exact (a0 a1 a2 a3 : V) :
    dlookupCertificate.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] lookupCertificate.val := by
  simp [dlookupCertificate,lookupCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dlookupRow_exact,dmemRel₃_exact,dpair₃Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dlookupCertificate_exact

theorem dtermOpRow_exact (a0 a1 a2 a3 a4 a5 : V) :
    dtermOpRow.holds ![a0,a1,a2,a3,a4,a5] ↔ V ⊧/![a0,a1,a2,a3,a4,a5] termOpRow.val := by
  simp [dtermOpRow,termOpRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dlookupCertificate_exact,dmemRel_exact,dqqBvarDef_exact,dqqFuncDef_exact,dqqFvarDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dtermOpRow_exact

theorem dtermChartReady_exact (a0 a1 a2 a3 : V) :
    dtermChartReady.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] termChartReady.val := by
  simp [dtermChartReady,termChartReady,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dpairDef_exact,dtermOpRow_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dtermChartReady_exact

theorem dvectorCertificate_exact (a0 a1 a2 a3 a4 a5 a6 : V) :
    dvectorCertificate.holds ![a0,a1,a2,a3,a4,a5,a6] ↔ V ⊧/![a0,a1,a2,a3,a4,a5,a6] vectorCertificate.val := by
  simp [dvectorCertificate,vectorCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dmemRel_exact,dpairDef_exact,dtermChartReady_exact,dvectorRow_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dvectorCertificate_exact

theorem dsubstRowAtom_exact (a0 a1 a2 a3 a4 : V) :
    dsubstRowAtom.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] substRowAtom.val := by
  simp [dsubstRowAtom,substRowAtom,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dqqNRelDef_exact,dqqRelDef_exact,dvectorCertificate_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dsubstRowAtom_exact

theorem dsubstRowBinary_exact (a0 a1 a2 a3 a4 : V) :
    dsubstRowBinary.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] substRowBinary.val := by
  simp [dsubstRowBinary,substRowBinary,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dmemRel₃_exact,dqqAndDef_exact,dqqOrDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dsubstRowBinary_exact

theorem dbinderLiftCertificate_exact (a0 a1 a2 a3 a4 : V) :
    dbinderLiftCertificate.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] binderLiftCertificate.val := by
  simp [dbinderLiftCertificate,binderLiftCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dqqBvarDef_exact,dvectorCertificate_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dbinderLiftCertificate_exact

theorem dsubstRowBinder_exact (a0 a1 a2 a3 a4 : V) :
    dsubstRowBinder.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] substRowBinder.val := by
  simp [dsubstRowBinder,substRowBinder,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbinderLiftCertificate_exact,dmemRel₃_exact,dqqAllDef_exact,dqqExsDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dsubstRowBinder_exact

theorem dsubstRowConstant_exact (a0 a1 a2 a3 a4 : V) :
    dsubstRowConstant.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] substRowConstant.val := by
  simp [dsubstRowConstant,substRowConstant,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dqqFalsumDef_exact,dqqVerumDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dsubstRowConstant_exact

theorem dsubstRow_exact (a0 a1 a2 a3 a4 : V) :
    dsubstRow.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] substRow.val := by
  simp [dsubstRow,substRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dsubstRowAtom_exact,dsubstRowBinary_exact,dsubstRowBinder_exact,dsubstRowConstant_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dsubstRow_exact

theorem dsubstCertificate_exact (a0 a1 a2 a3 a4 : V) :
    dsubstCertificate.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] substCertificate.val := by
  simp [dsubstCertificate,substCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dmemRel₃_exact,dpairDef_exact,dsubstRow_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dsubstCertificate_exact

theorem dnativeSingleTermSubst_exact (a0 a1 a2 a3 a4 : V) :
    dnativeSingleTermSubst.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] nativeSingleTermSubst.val := by
  simp [dnativeSingleTermSubst,nativeSingleTermSubst,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dsubstCertificate_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeSingleTermSubst_exact

theorem dnativeFreeCertificate_exact (a0 a1 a2 : V) :
    dnativeFreeCertificate.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] nativeFreeCertificate.val := by
  simp [dnativeFreeCertificate,nativeFreeCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dfreeShiftFormulaCertificate_exact,dnativeSingleTermSubst_exact,dqqFvarDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms dnativeFreeCertificate_exact

end TruthLib.RigidityFullReflection.SlotDictionary
