import TruthLib.SlotDictionaryBitsCheck
import TruthLib.SlotDictionaryScopes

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

theorem dnegRow_exact (a0 a1 a2 : V) :
    dnegRow.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] negRow.val := by
  simp [dnegRow,negRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dmemRel_exact,dqqAllDef_exact,dqqAndDef_exact,dqqExsDef_exact,dqqFalsumDef_exact,dqqNRelDef_exact,dqqOrDef_exact,dqqRelDef_exact,dqqVerumDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dnegRow_exact

theorem dnegCertificate_exact (a0 a1 a2 : V) :
    dnegCertificate.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] negCertificate.val := by
  simp [dnegCertificate,negCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dmemRel_exact,dnegRow_exact,dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dnegCertificate_exact

theorem dscopedTermRow_exact (a0 a1 a2 : V) :
    dscopedTermRow.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] scopedTermRow.val := by
  simp [dscopedTermRow,scopedTermRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dbitDef_exact,dqqBvarDef_exact,dqqFuncDef_exact,dqqFvarDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dscopedTermRow_exact

theorem dscopedTermCertificate_exact (a0 a1 a2 : V) :
    dscopedTermCertificate.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] scopedTermCertificate.val := by
  simp [dscopedTermCertificate,scopedTermCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dscopedTermRow_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dscopedTermCertificate_exact

theorem dscopedFormulaRow_exact (a0 a1 a2 a3 : V) :
    dscopedFormulaRow.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] scopedFormulaRow.val := by
  simp [dscopedFormulaRow,scopedFormulaRow,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dadjoinDef_exact,dmemRel_exact,dqqAllDef_exact,dqqAndDef_exact,dqqExsDef_exact,dqqFalsumDef_exact,dqqNRelDef_exact,dqqOrDef_exact,dqqRelDef_exact,dqqVerumDef_exact,dscopedTermCertificate_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dscopedFormulaRow_exact

theorem dscopedFormulaCertificate_exact (a0 a1 a2 a3 : V) :
    dscopedFormulaCertificate.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] scopedFormulaCertificate.val := by
  simp [dscopedFormulaCertificate,scopedFormulaCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dmemRel_exact,dpairDef_exact,dscopedFormulaRow_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dscopedFormulaCertificate_exact

theorem dnativeFormulaSetCertificate_exact (a0 a1 : V) :
    dnativeFormulaSetCertificate.holds ![a0,a1] ↔ V ⊧/![a0,a1] nativeFormulaSetCertificate.val := by
  simp [dnativeFormulaSetCertificate,nativeFormulaSetCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dscopedFormulaCertificate_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dnativeFormulaSetCertificate_exact

end TruthLib.RigidityFullReflection.SlotDictionary
