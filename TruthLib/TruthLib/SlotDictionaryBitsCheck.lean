import TruthLib.SlotDictionaryTagsCheck
import TruthLib.SlotDictionaryBits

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

theorem dpi₁Def_exact (a0 a1 : V) :
    dpi₁Def.holds ![a0,a1] ↔ V ⊧/![a0,a1] pi₁Def.val := by
  simp [dpi₁Def,pi₁Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dpi₁Def_exact

theorem dsubDef_exact (a0 a1 a2 : V) :
    dsubDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] subDef.val := by
  simp [dsubDef,subDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dsubDef_exact

theorem dfstIdxDef_exact (a0 a1 : V) :
    dfstIdxDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] fstIdxDef.val := by
  simp [dfstIdxDef,fstIdxDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpi₁Def_exact,dsubDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dfstIdxDef_exact

theorem ddivDef_exact (a0 a1 a2 : V) :
    ddivDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] divDef.val := by
  simp [ddivDef,divDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms ddivDef_exact

theorem dremDef_exact (a0 a1 a2 : V) :
    dremDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] remDef.val := by
  simp [dremDef,remDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    ddivDef_exact,dsubDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dremDef_exact

theorem dextDef_exact (a0 a1 a2 : V) :
    dextDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] extDef.val := by
  simp [dextDef,extDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    ddivDef_exact,dremDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dextDef_exact

theorem ddvd_exact (a0 a1 : V) :
    ddvd.holds ![a0,a1] ↔ V ⊧/![a0,a1] FirstOrder.Arithmetic.dvd.val := by
  simp [ddvd,FirstOrder.Arithmetic.dvd,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms ddvd_exact

theorem dlenbitDef_exact (a0 a1 : V) :
    dlenbitDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] lenbitDef.val := by
  simp [dlenbitDef,lenbitDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    ddivDef_exact,ddvd_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dlenbitDef_exact

theorem dpow2Def_exact (a0 : V) :
    dpow2Def.holds ![a0] ↔ V ⊧/![a0] pow2Def.val := by
  simp [dpow2Def,pow2Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    ddvd_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dpow2Def_exact

theorem dsqrtDef_exact (a0 a1 : V) :
    dsqrtDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] sqrtDef.val := by
  simp [dsqrtDef,sqrtDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dsqrtDef_exact

theorem dsppow2Def_exact (a0 : V) :
    dsppow2Def.holds ![a0] ↔ V ⊧/![a0] sppow2Def.val := by
  simp [dsppow2Def,sppow2Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dlenbitDef_exact,dpow2Def_exact,dsqrtDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dsppow2Def_exact

theorem dppow2Def_exact (a0 : V) :
    dppow2Def.holds ![a0] ↔ V ⊧/![a0] ppow2Def.val := by
  simp [dppow2Def,ppow2Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dlenbitDef_exact,dpow2Def_exact,dsppow2Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dppow2Def_exact

theorem dExpSequence_exact (a0 a1 a2 : V) :
    dExpSequence.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] Exponential.Seqₛ.def.val := by
  simp [dExpSequence,Exponential.Seqₛ.def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dextDef_exact,dppow2Def_exact,pow_four,sq,mul_assoc,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dExpSequence_exact

theorem dexponentialDef_exact (a0 a1 : V) :
    dexponentialDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] exponentialDef.val := by
  simp [dexponentialDef,exponentialDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dExpSequence_exact,dextDef_exact,dppow2Def_exact,pow_four,sq,mul_assoc,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dexponentialDef_exact

theorem dexpDef_exact (a0 a1 : V) :
    dexpDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] expDef.val := by
  simp [dexpDef,expDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dexponentialDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dexpDef_exact

theorem dbitDef_exact (a0 a1 : V) :
    dbitDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] bitDef.val := by
  simp [dbitDef,bitDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dexpDef_exact,dlenbitDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dbitDef_exact

theorem dinsertDef_exact (a0 a1 a2 : V) :
    dinsertDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] insertDef.val := by
  simp [dinsertDef,insertDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dexpDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dinsertDef_exact

theorem dbitSubsetDef_exact (a0 a1 : V) :
    dbitSubsetDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] bitSubsetDef.val := by
  simp [dbitSubsetDef,bitSubsetDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dbitSubsetDef_exact

theorem dmemRel_exact (a0 a1 a2 : V) :
    dmemRel.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] memRel.val := by
  simp [dmemRel,memRel,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dpairDef_exact,← sq,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dmemRel_exact

theorem dmemRel₃_exact (a0 a1 a2 a3 : V) :
    dmemRel₃.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] memRel₃.val := by
  simp [dmemRel₃,memRel₃,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dbitDef_exact,dpairDef_exact,← sq,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dmemRel₃_exact

end TruthLib.RigidityFullReflection.SlotDictionary
