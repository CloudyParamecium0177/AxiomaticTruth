import PropSnd.NumeralRule.SlotDictionaryAux

namespace ATPortableBounded.SlotDictionary
open ATPortableBounded ATPortableBounded.DirectRow

def dnativeBVMax : MacroFormula 3 :=
  (rowOr (.conj (.neg (.atom (.less (.var 2) (.var 1)))) (.atom (.eq (.var 0) (.var 2)))) (.conj (.neg (.atom (.less (.var 1) (.var 2)))) (.atom (.eq (.var 0) (.var 1)))))

def dnativeFormulaBVRow : MacroFormula 4 :=
  (rowOr (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 0) (.conj (rowOr (call4 dqqRelDef (.var 7) (dnat 2) (.var 4) (.var 3)) (call4 dqqNRelDef (.var 7) (dnat 2) (.var 4) (.var 3))) (.conj (call3 dadjoinDef (.var 3) (.var 2) (.var 1)) (.conj (call3 dadjoinDef (.var 1) (.var 0) .zero) (.exLt (.var 6) (.exLt (.var 7) (.conj (call3 dmemRel (.var 8) (.var 4) (.var 1)) (.conj (call3 dmemRel (.var 8) (.var 2) (.var 0)) (call3 dnativeBVMax (.var 10) (.var 1) (.var 0)))))))))))))) (rowOr (.conj (rowOr (call1 dqqVerumDef (.var 2)) (call1 dqqFalsumDef (.var 2))) (.atom (.eq (.var 3) .zero))) (rowOr (.exLt (.var 2) (.exLt (.var 3) (.conj (rowOr (call3 dqqAndDef (.var 4) (.var 1) (.var 0)) (call3 dqqOrDef (.var 4) (.var 1) (.var 0))) (.exLt (.var 2) (.exLt (.var 3) (.conj (call3 dmemRel (.var 4) (.var 3) (.var 1)) (.conj (call3 dmemRel (.var 4) (.var 2) (.var 0)) (call3 dnativeBVMax (.var 7) (.var 1) (.var 0))))))))) (.exLt (.var 2) (.conj (rowOr (call2 dqqAllDef (.var 3) (.var 0)) (call2 dqqExsDef (.var 3) (.var 0))) (.exLt (.var 1) (.conj (call3 dmemRel (.var 2) (.var 1) (.var 0)) (rowOr (.conj (.atom (.eq (.var 0) .zero)) (.atom (.eq (.var 5) .zero))) (.atom (.eq (.var 0) (.add (.var 5) .one)))))))))))

def dnativeTermBVRow : MacroFormula 3 :=
  (rowOr (.exLt (.var 1) (.conj (call2 dqqBvarDef (.var 2) (.var 0)) (.atom (.eq (.var 3) (.add (.var 0) .one))))) (rowOr (.exLt (.var 1) (.conj (call2 dqqFvarDef (.var 2) (.var 0)) (.atom (.eq (.var 3) .zero)))) (rowOr (.exLt (.var 1) (.conj (call4 dqqFuncDef (.var 2) .zero (.var 0) .zero) (.atom (.eq (.var 3) .zero)))) (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 0) (.conj (call4 dqqFuncDef (.var 6) (dnat 2) (.var 4) (.var 3)) (.conj (call3 dadjoinDef (.var 3) (.var 2) (.var 1)) (.conj (call3 dadjoinDef (.var 1) (.var 0) .zero) (.exLt (.var 5) (.exLt (.var 6) (.conj (call3 dmemRel (.var 7) (.var 4) (.var 1)) (.conj (call3 dmemRel (.var 7) (.var 2) (.var 0)) (call3 dnativeBVMax (.var 9) (.var 1) (.var 0)))))))))))))))))

def dnativeTermBVTable : MacroFormula 1 :=
  (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call3 dnativeTermBVRow (.var 3) (.var 1) (.var 0)))))))

def dbvCertificate : MacroFormula 3 :=
  (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (.conj (call1 dnativeTermBVTable (.var 0)) (.conj (call3 dmemRel (.var 1) (.var 3) (.var 4)) (allLt (.var 1) (mImp (call2 dbitDef (.var 0) (.var 2)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call4 dnativeFormulaBVRow (.var 4) (.var 3) (.var 1) (.var 0))))))))))))

def dconcatRow : MacroFormula 4 :=
  (rowOr (.conj (.atom (.eq (.var 2) .zero)) (call3 dadjoinDef (.var 3) (.var 1) .zero)) (.exLt (.var 2) (.exLt (.var 3) (.conj (call3 dadjoinDef (.var 4) (.var 1) (.var 0)) (.exLt (.var 2) (.conj (call3 dmemRel (.var 3) (.var 1) (.var 0)) (call3 dadjoinDef (.var 6) (.var 2) (.var 0))))))))

def dconcatCertificate : MacroFormula 4 :=
  (.conj (call3 dmemRel (.var 0) (.var 2) (.var 3)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call4 dconcatRow (.var 3) (.var 4) (.var 1) (.var 0))))))))

def dnativeFvarVecCertificate : MacroFormula 4 :=
  (.conj (call3 dmemRel (.var 0) (.var 2) (.var 3)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (rowOr (.conj (.atom (.eq (.var 1) .zero)) (.atom (.eq (.var 0) .zero))) (.exLt (.var 1) (.conj (.atom (.eq (.add (.var 0) .one) (.var 2))) (.exLt (.var 4) (.conj (call3 dmemRel (.var 5) (.var 1) (.var 0)) (.exLt (.var 6) (.exLt (.var 7) (.conj (call2 dqqFvarDef (.var 1) (.var 3)) (call4 dconcatCertificate (.var 0) (.var 1) (.var 2) (.var 4))))))))))))))))

def dnativeImpCertificate : MacroFormula 4 :=
  (.exLt (.var 3) (.conj (call3 dnegCertificate (.var 1) (.var 2) (.var 0)) (call3 dqqOrDef (.var 4) (.var 0) (.var 3))))

def dnativeInductionArgs : MacroFormula 3 :=
  (.conj (call4 dqqFuncDef (.var 1) .zero .zero .zero) (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 3) (.conj (call2 dqqBvarDef (.var 3) .zero) (.conj (call4 dqqFuncDef (.var 2) .zero .one .zero) (.conj (call3 dadjoinDef (.var 1) (.var 3) (.var 0)) (.conj (call3 dadjoinDef (.var 0) (.var 2) .zero) (call4 dqqFuncDef (.var 6) (dnat 2) .zero (.var 1)))))))))))

def dnativeInductionBodyCertificate : MacroFormula 3 :=
  (.exLt (.var 0) (.exLt (.var 1) (.conj (call3 dnativeInductionArgs (.var 2) (.var 1) (.var 0)) (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 6) (.exLt (.var 7) (.conj (call5 dnativeSingleTermSubst (.var 3) (.var 2) (.var 7) (.var 9) (.var 5)) (.conj (call5 dnativeSingleTermSubst (.var 1) (.var 0) (.var 6) (.var 9) (.var 4)) (.exLt (.var 8) (.exLt (.var 9) (.conj (call4 dnativeImpCertificate (.var 0) (.var 11) (.var 6) (.var 1)) (.exLt (.var 10) (.exLt (.var 11) (.conj (call2 dqqAllDef (.var 1) (.var 3)) (.conj (call2 dqqAllDef (.var 0) (.var 13)) (.exLt (.var 12) (.exLt (.var 13) (.exLt (.var 14) (.conj (call4 dnativeImpCertificate (.var 1) (.var 4) (.var 3) (.var 2)) (call4 dnativeImpCertificate (.var 0) (.var 12) (.var 2) (.var 17))))))))))))))))))))))))

def duniversalIterationCertificate : MacroFormula 4 :=
  (.conj (call3 dmemRel (.var 0) (.var 2) (.var 3)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (rowOr (.conj (.atom (.eq (.var 1) .zero)) (.atom (.eq (.var 0) (.var 4)))) (.exLt (.var 1) (.conj (.atom (.eq (.add (.var 0) .one) (.var 2))) (.exLt (.var 4) (.conj (call3 dmemRel (.var 5) (.var 1) (.var 0)) (call2 dqqAllDef (.var 2) (.var 0)))))))))))))

def dnativePAInductionCertificate : MacroFormula 2 :=
  (.exLt (.add (.var 1) .one) (.exLt (.add (.var 2) .one) (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 6) (.exLt (.var 7) (.conj (call4 duniversalIterationCertificate (.var 5) (.var 6) (.var 7) (.var 9)) (.conj (call4 dscopedFormulaCertificate (.var 4) (.var 3) (.var 7) (.var 6)) (.conj (call3 dbvCertificate (.var 2) (.var 6) (.var 7)) (.conj (call4 dfreeShiftFormulaCertificate (.var 1) (.var 0) (.var 6) (.var 6)) (.exLt (.var 8) (.exLt (.var 9) (.exLt (.var 10) (.conj (call4 dnativeFvarVecCertificate (.var 1) (.var 0) (.var 10) (.var 2)) (.exLt (.var 11) (.exLt (.var 12) (.exLt (.var 13) (.conj (call5 dsubstCertificate (.var 1) (.var 0) (.var 5) (.var 12) (.var 2)) (.exLt (.add (.var 2) .one) (.exLt (.var 15) (.exLt (.var 16) (.exLt (.var 17) (.conj (call4 dscopedFormulaCertificate (.var 2) (.var 1) .one (.var 3)) (call3 dnativeInductionBodyCertificate (.var 0) (.var 3) (.var 6)))))))))))))))))))))))))))

end ATPortableBounded.SlotDictionary
