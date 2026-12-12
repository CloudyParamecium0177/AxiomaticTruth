import TruthLib.SlotDictionaryScopesCheck
import TruthLib.SlotDictionaryShift

namespace TruthLib.RigidityFullReflection.SlotDictionary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem dfreeTermShiftRow_exact (a0 a1 a2 : V) :
    dfreeTermShiftRow.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] freeTermShiftRow.val := by
  simp [dfreeTermShiftRow,freeTermShiftRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dmemRel_exact,dqqBvarDef_exact,dqqFuncDef_exact,dqqFvarDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dfreeTermShiftRow_exact

theorem dfreeShiftChartReady_exact (a0 : V) :
    dfreeShiftChartReady.holds ![a0] ↔ V ⊧/![a0] freeShiftChartReady.val := by
  simp [dfreeShiftChartReady,freeShiftChartReady,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dfreeTermShiftRow_exact,dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dfreeShiftChartReady_exact

theorem dvectorRow_exact (a0 a1 a2 a3 : V) :
    dvectorRow.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] vectorRow.val := by
  simp [dvectorRow,vectorRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dmemRel_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dvectorRow_exact

theorem dfreeShiftVecCertificate_exact (a0 a1 a2 a3 : V) :
    dfreeShiftVecCertificate.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] freeShiftVecCertificate.val := by
  simp [dfreeShiftVecCertificate,freeShiftVecCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dfreeShiftChartReady_exact,dmemRel_exact,dpairDef_exact,dvectorRow_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dfreeShiftVecCertificate_exact

theorem dfreeShiftFormulaRow_exact (a0 a1 a2 a3 : V) :
    dfreeShiftFormulaRow.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] freeShiftFormulaRow.val := by
  simp [dfreeShiftFormulaRow,freeShiftFormulaRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dfreeShiftVecCertificate_exact,dmemRel_exact,dqqAllDef_exact,dqqAndDef_exact,dqqExsDef_exact,dqqFalsumDef_exact,dqqNRelDef_exact,dqqOrDef_exact,dqqRelDef_exact,dqqVerumDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dfreeShiftFormulaRow_exact

theorem dfreeShiftFormulaCertificate_exact (a0 a1 a2 a3 : V) :
    dfreeShiftFormulaCertificate.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] freeShiftFormulaCertificate.val := by
  simp [dfreeShiftFormulaCertificate,freeShiftFormulaCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dfreeShiftFormulaRow_exact,dmemRel_exact,dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dfreeShiftFormulaCertificate_exact

theorem dcontextShiftCertificate_exact (a0 a1 a2 : V) :
    dcontextShiftCertificate.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] contextShiftCertificate.val := by
  simp [dcontextShiftCertificate,contextShiftCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dfreeShiftFormulaCertificate_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dcontextShiftCertificate_exact

end TruthLib.RigidityFullReflection.SlotDictionary
