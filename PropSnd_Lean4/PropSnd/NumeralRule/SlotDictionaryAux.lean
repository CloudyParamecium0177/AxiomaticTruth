import PropSnd.NumeralRule.SlotDictionarySubst

namespace ATPortableBounded.SlotDictionary
open ATPortableBounded ATPortableBounded.DirectRow

def dnativeNumeralAddOne : MacroFormula 2 :=
  (.exLt (.var 0) (.exLt (.var 0) (.conj (call4 dqqFuncDef (.var 2) (dnat 2) .zero (.var 1)) (.conj (call3 dadjoinDef (.var 1) (.var 3) (.var 0)) (call3 dadjoinDef (.var 0) (dnat 19) .zero)))))

def dnativeNumeralRow : MacroFormula 3 :=
  (rowOr (.conj (.atom (.eq (.var 1) .zero)) (.atom (.eq (.var 2) (dnat 7)))) (rowOr (.conj (.atom (.eq (.var 1) .one)) (.atom (.eq (.var 2) (dnat 19)))) (.exLt (.var 1) (.conj (.neg (.atom (.eq (.var 0) .zero))) (.conj (.atom (.eq (.var 2) (.add (.var 0) .one))) (.exLt (.var 1) (.conj (call3 dmemRel (.var 2) (.var 1) (.var 0)) (call2 dnativeNumeralAddOne (.var 4) (.var 0)))))))))

def dnativeNumeralCertificate : MacroFormula 3 :=
  (.conj (call3 dmemRel (.var 0) (.var 1) (.var 2)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call3 dnativeNumeralRow (.var 3) (.var 1) (.var 0))))))))

def dnativeSingleNumeralSubst : MacroFormula 6 :=
  (.exLt (.var 1) (.exLt (.var 0) (.conj (call3 dadjoinDef (.var 1) (.var 0) .zero) (.conj (call3 dnativeNumeralCertificate (.var 2) (.var 5) (.var 0)) (call5 dsubstCertificate (.var 3) (.var 4) (.var 1) (.var 6) (.var 7))))))

def dnativePaddingOneAnd : MacroFormula 2 :=
  (.exLt (.var 0) (.conj (call1 dqqVerumDef (.var 0)) (call3 dqqAndDef (.var 1) (.var 0) (.var 2))))

def dnativePaddingRow : MacroFormula 3 :=
  (rowOr (.conj (.atom (.eq (.var 1) .zero)) (call1 dqqVerumDef (.var 2))) (.exLt (.var 1) (.conj (.atom (.eq (.var 2) (.add (.var 0) .one))) (.exLt (.var 1) (.conj (call3 dmemRel (.var 2) (.var 1) (.var 0)) (call2 dnativePaddingOneAnd (.var 4) (.var 0)))))))

def dnativePaddingCertificate : MacroFormula 3 :=
  (.conj (call3 dmemRel (.var 0) (.var 1) (.var 2)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call3 dnativePaddingRow (.var 3) (.var 1) (.var 0))))))))

def dnativeNumeralParamStep : MacroFormula 6 :=
  (.exLt (.var 1) (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 0) (.conj (call3 dadjoinDef (.var 3) (.var 2) (.var 1)) (.conj (call3 dadjoinDef (.var 1) (.var 0) .zero) (.conj (call2 dqqBvarDef (.var 0) .zero) (.conj (call3 dnativeNumeralCertificate (.var 4) (.var 7) (.var 2)) (call5 dsubstCertificate (.var 5) (.var 6) (.var 3) (.var 8) (.var 9))))))))))

def dnumParamBounded : MacroFormula 4 :=
  (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 2) (call6 dnativeNumeralParamStep (.var 2) (.var 1) (.var 0) (.var 4) (.var 5) (.var 6)))))

def dstagePairOut : MacroFormula 5 :=
  (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dqqOrDef (.var 1) (.var 3) (.var 5)) (.conj (call3 dqqOrDef (.var 0) (.var 4) (.var 6)) (call3 dpairDef (.var 2) (.var 1) (.var 0))))))

def dstageOutputs : MacroFormula 7 :=
  (.exLt (.var 0) (.conj (call4 dnumParamBounded (.var 1) (.var 2) (.var 5) (.var 0)) (.exLt (.var 1) (.conj (call4 dnumParamBounded (.var 2) (.var 3) (.var 7) (.var 0)) (call5 dstagePairOut (.var 8) (.var 4) (.var 5) (.var 1) (.var 0))))))

end ATPortableBounded.SlotDictionary
