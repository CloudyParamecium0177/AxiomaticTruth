import PropSnd.NumeralRule.SlotDictionaryShift

namespace ATPortableBounded.SlotDictionary
open ATPortableBounded ATPortableBounded.DirectRow

def dlookupRow : MacroFormula 4 :=
  (rowOr (.conj (.atom (.eq (.var 1) .zero)) (.atom (.eq (.var 3) .zero))) (.exLt (.var 1) (.exLt (.var 2) (.conj (call3 dadjoinDef (.var 3) (.var 1) (.var 0)) (rowOr (.conj (.atom (.eq (.var 4) .zero)) (.atom (.eq (.var 5) (.var 1)))) (.exLt (.var 4) (.conj (.atom (.eq (.var 5) (.add (.var 0) .one))) (call4 dmemRel₃ (.var 3) (.var 1) (.var 0) (.var 6)))))))))

def dlookupCertificate : MacroFormula 4 :=
  (.conj (call4 dmemRel₃ (.var 0) (.var 1) (.var 2) (.var 3)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.exLt (.add (.var 2) .one) (.conj (call4 dpair₃Def (.var 3) (.var 2) (.var 1) (.var 0)) (call4 dlookupRow (.var 4) (.var 2) (.var 1) (.var 0)))))))))

def dtermOpRow : MacroFormula 6 :=
  (rowOr (.exLt (.var 4) (.conj (call2 dqqBvarDef (.var 5) (.var 0)) (rowOr (.conj (.atom (.eq (.var 3) .zero)) (.exLt (.var 2) (call4 dlookupCertificate (.var 0) (.var 5) (.var 1) (.var 7)))) (.conj (.neg (.atom (.eq (.var 3) .zero))) (call2 dqqBvarDef (.var 6) (.add (.var 0) .one)))))) (rowOr (.exLt (.var 4) (.conj (call2 dqqFvarDef (.var 5) (.var 0)) (.atom (.eq (.var 5) (.var 6))))) (rowOr (.exLt (.var 4) (.conj (call4 dqqFuncDef (.var 5) .zero (.var 0) .zero) (.atom (.eq (.var 5) (.var 6))))) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 0) (.conj (call4 dqqFuncDef (.var 9) (dnat 2) (.var 4) (.var 3)) (.conj (call3 dadjoinDef (.var 3) (.var 2) (.var 1)) (.conj (call3 dadjoinDef (.var 1) (.var 0) .zero) (.exLt (.var 5) (.exLt (.var 6) (.conj (call3 dmemRel (.var 7) (.var 4) (.var 1)) (.conj (call3 dmemRel (.var 7) (.var 2) (.var 0)) (.exLt (.var 12) (.exLt (.var 0) (.conj (call4 dqqFuncDef (.var 14) (dnat 2) (.var 8) (.var 1)) (.conj (call3 dadjoinDef (.var 1) (.var 3) (.var 0)) (call3 dadjoinDef (.var 0) (.var 2) .zero))))))))))))))))))))

def dtermChartReady : MacroFormula 4 :=
  (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call6 dtermOpRow (.var 3) (.var 4) (.var 5) (.var 6) (.var 1) (.var 0)))))))

def dvectorCertificate : MacroFormula 7 :=
  (.conj (call4 dtermChartReady (.var 0) (.var 1) (.var 3) (.var 4)) (.conj (call3 dmemRel (.var 2) (.var 5) (.var 6)) (allLt (.var 2) (mImp (call2 dbitDef (.var 0) (.var 3)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call4 dvectorRow (.var 3) (.var 5) (.var 1) (.var 0)))))))))

def dsubstRowAtom : MacroFormula 5 :=
  (rowOr (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 6) (.exLt (.var 7) (.conj (call4 dqqRelDef (.var 10) (.var 6) (.var 5) (.var 4)) (.conj (call7 dvectorCertificate (.var 2) (.var 1) (.var 0) .zero (.var 9) (.var 4) (.var 3)) (call4 dqqRelDef (.var 11) (.var 6) (.var 5) (.var 3))))))))))) (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 6) (.exLt (.var 7) (.conj (call4 dqqNRelDef (.var 10) (.var 6) (.var 5) (.var 4)) (.conj (call7 dvectorCertificate (.var 2) (.var 1) (.var 0) .zero (.var 9) (.var 4) (.var 3)) (call4 dqqNRelDef (.var 11) (.var 6) (.var 5) (.var 3))))))))))))

def dsubstRowBinary : MacroFormula 5 :=
  (rowOr (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 2) (.exLt (.var 3) (.conj (call3 dqqAndDef (.var 7) (.var 3) (.var 2)) (.conj (call4 dmemRel₃ (.var 4) (.var 6) (.var 3) (.var 1)) (.conj (call4 dmemRel₃ (.var 4) (.var 6) (.var 2) (.var 0)) (call3 dqqAndDef (.var 8) (.var 1) (.var 0))))))))) (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 2) (.exLt (.var 3) (.conj (call3 dqqOrDef (.var 7) (.var 3) (.var 2)) (.conj (call4 dmemRel₃ (.var 4) (.var 6) (.var 3) (.var 1)) (.conj (call4 dmemRel₃ (.var 4) (.var 6) (.var 2) (.var 0)) (call3 dqqOrDef (.var 8) (.var 1) (.var 0))))))))))

def dbinderLiftCertificate : MacroFormula 5 :=
  (.exLt (.var 4) (.exLt (.var 5) (.exLt (.add .one .one) (.exLt (.add .one .one) (.conj (.atom (.eq (.var 1) .one)) (.conj (.atom (.eq (.var 0) .zero)) (.conj (call2 dqqBvarDef (.var 2) (.var 0)) (.conj (call3 dadjoinDef (.var 8) (.var 2) (.var 3)) (call7 dvectorCertificate (.var 4) (.var 5) (.var 6) (.var 1) (.var 0) (.var 7) (.var 3))))))))))

def dsubstRowBinder : MacroFormula 5 :=
  (rowOr (.exLt (.var 3) (.exLt (.var 1) (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 6) (.conj (call2 dqqAllDef (.var 9) (.var 5)) (.conj (call5 dbinderLiftCertificate (.var 2) (.var 1) (.var 0) (.var 8) (.var 3)) (.conj (call4 dmemRel₃ (.var 6) (.var 3) (.var 5) (.var 4)) (call2 dqqAllDef (.var 10) (.var 4))))))))))) (.exLt (.var 3) (.exLt (.var 1) (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 6) (.conj (call2 dqqExsDef (.var 9) (.var 5)) (.conj (call5 dbinderLiftCertificate (.var 2) (.var 1) (.var 0) (.var 8) (.var 3)) (.conj (call4 dmemRel₃ (.var 6) (.var 3) (.var 5) (.var 4)) (call2 dqqExsDef (.var 10) (.var 4))))))))))))

def dsubstRowConstant : MacroFormula 5 :=
  (rowOr (.conj (call1 dqqVerumDef (.var 3)) (call1 dqqVerumDef (.var 4))) (.conj (call1 dqqFalsumDef (.var 3)) (call1 dqqFalsumDef (.var 4))))

def dsubstRow : MacroFormula 5 :=
  (rowOr (call5 dsubstRowAtom (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (rowOr (call5 dsubstRowConstant (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (rowOr (call5 dsubstRowBinary (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (call5 dsubstRowBinder (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)))))

def dsubstCertificate : MacroFormula 5 :=
  (.conj (call4 dmemRel₃ (.var 0) (.var 2) (.var 3) (.var 4)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.exLt (.add (.var 2) .one) (.exLt (.add (.var 3) .one) (.conj (call3 dpairDef (.var 4) (.var 3) (.var 2)) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call5 dsubstRow (.var 5) (.var 6) (.var 3) (.var 1) (.var 0)))))))))))

def dnativeSingleTermSubst : MacroFormula 5 :=
  (.exLt (.var 0) (.conj (call3 dadjoinDef (.var 0) (.var 3) .zero) (call5 dsubstCertificate (.var 1) (.var 2) (.var 0) (.var 4) (.var 5))))

def dnativeFreeCertificate : MacroFormula 3 :=
  (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 5) (.conj (call2 dqqFvarDef (.var 5) .zero) (.conj (call4 dfreeShiftFormulaCertificate (.var 3) (.var 2) (.var 7) (.var 4)) (call5 dnativeSingleTermSubst (.var 1) (.var 0) (.var 5) (.var 4) (.var 8))))))))))

end ATPortableBounded.SlotDictionary
