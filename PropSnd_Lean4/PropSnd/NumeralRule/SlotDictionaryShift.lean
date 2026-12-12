import PropSnd.NumeralRule.SlotDictionaryScopes

namespace ATPortableBounded.SlotDictionary
open ATPortableBounded ATPortableBounded.DirectRow

def dfreeTermShiftRow : MacroFormula 3 :=
  (rowOr (.exLt (.var 1) (.conj (call2 dqqBvarDef (.var 2) (.var 0)) (.atom (.eq (.var 2) (.var 3))))) (rowOr (.exLt (.var 1) (.conj (call2 dqqFvarDef (.var 2) (.var 0)) (call2 dqqFvarDef (.var 3) (.add (.var 0) .one)))) (rowOr (.exLt (.var 1) (.conj (call4 dqqFuncDef (.var 2) .zero (.var 0) .zero) (.atom (.eq (.var 2) (.var 3))))) (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 0) (.conj (call4 dqqFuncDef (.var 6) (dnat 2) (.var 4) (.var 3)) (.conj (call3 dadjoinDef (.var 3) (.var 2) (.var 1)) (.conj (call3 dadjoinDef (.var 1) (.var 0) .zero) (.exLt (.var 5) (.exLt (.var 6) (.conj (call3 dmemRel (.var 7) (.var 4) (.var 1)) (.conj (call3 dmemRel (.var 7) (.var 2) (.var 0)) (.exLt (.var 9) (.exLt (.var 0) (.conj (call4 dqqFuncDef (.var 11) (dnat 2) (.var 8) (.var 1)) (.conj (call3 dadjoinDef (.var 1) (.var 3) (.var 0)) (call3 dadjoinDef (.var 0) (.var 2) .zero))))))))))))))))))))

def dfreeShiftChartReady : MacroFormula 1 :=
  (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call3 dfreeTermShiftRow (.var 3) (.var 1) (.var 0)))))))

def dvectorRow : MacroFormula 4 :=
  (rowOr (.conj (.atom (.eq (.var 2) .zero)) (.atom (.eq (.var 3) .zero))) (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 5) (.exLt (.var 6) (.conj (call3 dadjoinDef (.var 6) (.var 3) (.var 2)) (.conj (call3 dadjoinDef (.var 7) (.var 1) (.var 0)) (.conj (call3 dmemRel (.var 4) (.var 3) (.var 1)) (call3 dmemRel (.var 5) (.var 2) (.var 0))))))))))

def dfreeShiftVecCertificate : MacroFormula 4 :=
  (.conj (call1 dfreeShiftChartReady (.var 0)) (.conj (call3 dmemRel (.var 1) (.var 2) (.var 3)) (allLt (.var 1) (mImp (call2 dbitDef (.var 0) (.var 2)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call4 dvectorRow (.var 3) (.var 4) (.var 1) (.var 0)))))))))

def dfreeShiftFormulaRow : MacroFormula 4 :=
  (rowOr (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 4) (.conj (call4 dqqRelDef (.var 5) (.var 2) (.var 1) (.var 0)) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 6) (.conj (call4 dfreeShiftVecCertificate (.var 1) (.var 0) (.var 3) (.var 2)) (call4 dqqRelDef (.var 9) (.var 5) (.var 4) (.var 2)))))))))) (rowOr (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 4) (.conj (call4 dqqNRelDef (.var 5) (.var 2) (.var 1) (.var 0)) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 6) (.conj (call4 dfreeShiftVecCertificate (.var 1) (.var 0) (.var 3) (.var 2)) (call4 dqqNRelDef (.var 9) (.var 5) (.var 4) (.var 2)))))))))) (rowOr (.conj (call1 dqqVerumDef (.var 2)) (call1 dqqVerumDef (.var 3))) (rowOr (.conj (call1 dqqFalsumDef (.var 2)) (call1 dqqFalsumDef (.var 3))) (rowOr (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 2) (.exLt (.var 3) (.conj (call3 dqqAndDef (.var 6) (.var 3) (.var 2)) (.conj (call3 dmemRel (.var 4) (.var 3) (.var 1)) (.conj (call3 dmemRel (.var 4) (.var 2) (.var 0)) (call3 dqqAndDef (.var 7) (.var 1) (.var 0))))))))) (rowOr (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 2) (.exLt (.var 3) (.conj (call3 dqqOrDef (.var 6) (.var 3) (.var 2)) (.conj (call3 dmemRel (.var 4) (.var 3) (.var 1)) (.conj (call3 dmemRel (.var 4) (.var 2) (.var 0)) (call3 dqqOrDef (.var 7) (.var 1) (.var 0))))))))) (rowOr (.exLt (.var 2) (.exLt (.var 1) (.conj (call2 dqqAllDef (.var 4) (.var 1)) (.conj (call3 dmemRel (.var 2) (.var 1) (.var 0)) (call2 dqqAllDef (.var 5) (.var 0)))))) (.exLt (.var 2) (.exLt (.var 1) (.conj (call2 dqqExsDef (.var 4) (.var 1)) (.conj (call3 dmemRel (.var 2) (.var 1) (.var 0)) (call2 dqqExsDef (.var 5) (.var 0)))))))))))))

def dfreeShiftFormulaCertificate : MacroFormula 4 :=
  (.conj (call3 dmemRel (.var 0) (.var 2) (.var 3)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call4 dfreeShiftFormulaRow (.var 3) (.var 4) (.var 1) (.var 0))))))))

def dcontextShiftCertificate : MacroFormula 3 :=
  (.conj (allLt (.var 1) (mImp (call2 dbitDef (.var 0) (.var 2)) (.exLt (.var 3) (.conj (call2 dbitDef (.var 0) (.var 4)) (.exLt (.var 2) (.exLt (.var 3) (call4 dfreeShiftFormulaCertificate (.var 1) (.var 0) (.var 3) (.var 2)))))))) (allLt (.var 2) (mImp (call2 dbitDef (.var 0) (.var 3)) (.exLt (.var 2) (.conj (call2 dbitDef (.var 0) (.var 3)) (.exLt (.var 2) (.exLt (.var 3) (call4 dfreeShiftFormulaCertificate (.var 1) (.var 0) (.var 2) (.var 3)))))))))

end ATPortableBounded.SlotDictionary
