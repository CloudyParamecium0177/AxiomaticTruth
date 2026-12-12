import PropSnd.NumeralRule.SlotDictionarySubst

namespace ATPortableBounded.SlotDictionary
open ATPortableBounded ATPortableBounded.DirectRow

/-- The sole input of the rule row is its theory-axiom predicate.
The same code serves the inner PA proof and the outer Slot proof. -/
def concreteLeaves (ax : MacroFormula 2) : Leaves where
  allIntroGraph := dallIntroGraph
  andIntroGraph := dandIntroGraph
  axLGraph := daxLGraph
  axiomCheck := ax
  axmGraph := daxmGraph
  bitSubsetDef := dbitSubsetDef
  contextShiftCertificate := dcontextShiftCertificate
  cutRuleGraph := dcutRuleGraph
  exsIntroGraph := dexsIntroGraph
  fstIdxDef := dfstIdxDef
  insertDef := dinsertDef
  memberLeaf := dbitDef
  nativeFormulaSetCertificate := dnativeFormulaSetCertificate
  nativeFreeCertificate := dnativeFreeCertificate
  nativeSingleTermSubst := dnativeSingleTermSubst
  negCertificate := dnegCertificate
  orIntroGraph := dorIntroGraph
  qqAllDef := dqqAllDef
  qqAndDef := dqqAndDef
  qqExsDef := dqqExsDef
  qqOrDef := dqqOrDef
  qqVerumDef := dqqVerumDef
  scopedFormulaCertificate := dscopedFormulaCertificate
  scopedTermCertificate := dscopedTermCertificate
  shiftRuleGraph := dshiftRuleGraph
  verumIntroGraph := dverumIntroGraph
  wkRuleGraph := dwkRuleGraph

end ATPortableBounded.SlotDictionary
