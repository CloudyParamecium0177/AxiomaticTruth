import PropSnd.NumeralRule.SlotDictionaryBits

namespace ATPortableBounded.SlotDictionary
open ATPortableBounded ATPortableBounded.DirectRow

def dnegRow : MacroFormula 3 :=
  (rowOr (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 3) (.conj (call4 dqqRelDef (.var 4) (.var 2) (.var 1) (.var 0)) (call4 dqqNRelDef (.var 5) (.var 2) (.var 1) (.var 0)))))) (rowOr (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 3) (.conj (call4 dqqNRelDef (.var 4) (.var 2) (.var 1) (.var 0)) (call4 dqqRelDef (.var 5) (.var 2) (.var 1) (.var 0)))))) (rowOr (.conj (call1 dqqVerumDef (.var 1)) (call1 dqqFalsumDef (.var 2))) (rowOr (.conj (call1 dqqFalsumDef (.var 1)) (call1 dqqVerumDef (.var 2))) (rowOr (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 2) (.exLt (.var 3) (.conj (call3 dqqAndDef (.var 5) (.var 3) (.var 2)) (.conj (call3 dmemRel (.var 4) (.var 3) (.var 1)) (.conj (call3 dmemRel (.var 4) (.var 2) (.var 0)) (call3 dqqOrDef (.var 6) (.var 1) (.var 0))))))))) (rowOr (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 2) (.exLt (.var 3) (.conj (call3 dqqOrDef (.var 5) (.var 3) (.var 2)) (.conj (call3 dmemRel (.var 4) (.var 3) (.var 1)) (.conj (call3 dmemRel (.var 4) (.var 2) (.var 0)) (call3 dqqAndDef (.var 6) (.var 1) (.var 0))))))))) (rowOr (.exLt (.var 1) (.exLt (.var 1) (.conj (call2 dqqAllDef (.var 3) (.var 1)) (.conj (call3 dmemRel (.var 2) (.var 1) (.var 0)) (call2 dqqExsDef (.var 4) (.var 0)))))) (.exLt (.var 1) (.exLt (.var 1) (.conj (call2 dqqExsDef (.var 3) (.var 1)) (.conj (call3 dmemRel (.var 2) (.var 1) (.var 0)) (call2 dqqAllDef (.var 4) (.var 0)))))))))))))

def dnegCertificate : MacroFormula 3 :=
  (.conj (call3 dmemRel (.var 0) (.var 1) (.var 2)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call3 dnegRow (.var 3) (.var 1) (.var 0))))))))

def dscopedTermRow : MacroFormula 3 :=
  (rowOr (.exLt (.var 2) (.conj (call2 dqqBvarDef (.var 3) (.var 0)) (.atom (.less (.var 0) (.var 2))))) (rowOr (.exLt (.var 2) (call2 dqqFvarDef (.var 3) (.var 0))) (rowOr (.exLt (.var 2) (.conj (call4 dqqFuncDef (.var 3) .zero (.var 0) .zero) (rowOr (.atom (.eq (.var 0) .zero)) (.atom (.eq (.var 0) .one))))) (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 0) (.conj (call4 dqqFuncDef (.var 7) (dnat 2) (.var 4) (.var 3)) (.conj (rowOr (.atom (.eq (.var 4) .zero)) (.atom (.eq (.var 4) .one))) (.conj (call3 dadjoinDef (.var 3) (.var 2) (.var 1)) (.conj (call3 dadjoinDef (.var 1) (.var 0) .zero) (.conj (call2 dbitDef (.var 2) (.var 5)) (call2 dbitDef (.var 0) (.var 5)))))))))))))))

def dscopedTermCertificate : MacroFormula 3 :=
  (.conj (call2 dbitDef (.var 2) (.var 0)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (call3 dscopedTermRow (.var 1) (.var 2) (.var 0)))))

def dscopedFormulaRow : MacroFormula 4 :=
  (rowOr (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 0) (.conj (rowOr (call4 dqqRelDef (.var 8) (dnat 2) (.var 4) (.var 3)) (call4 dqqNRelDef (.var 8) (dnat 2) (.var 4) (.var 3))) (.conj (rowOr (.atom (.eq (.var 4) .zero)) (.atom (.eq (.var 4) .one))) (.conj (call3 dadjoinDef (.var 3) (.var 2) (.var 1)) (.conj (call3 dadjoinDef (.var 1) (.var 0) .zero) (.exLt (.var 6) (.exLt (.var 7) (.conj (call3 dscopedTermCertificate (.var 1) (.var 9) (.var 4)) (call3 dscopedTermCertificate (.var 0) (.var 9) (.var 2)))))))))))))) (rowOr (call1 dqqVerumDef (.var 3)) (rowOr (call1 dqqFalsumDef (.var 3)) (rowOr (.exLt (.var 3) (.exLt (.var 4) (.conj (rowOr (call3 dqqAndDef (.var 5) (.var 1) (.var 0)) (call3 dqqOrDef (.var 5) (.var 1) (.var 0))) (.conj (call3 dmemRel (.var 2) (.var 1) (.var 4)) (call3 dmemRel (.var 2) (.var 0) (.var 4)))))) (.exLt (.var 3) (.conj (rowOr (call2 dqqAllDef (.var 4) (.var 0)) (call2 dqqExsDef (.var 4) (.var 0))) (call3 dmemRel (.var 1) (.var 0) (.add (.var 3) .one))))))))

def dscopedFormulaCertificate : MacroFormula 4 :=
  (.conj (call3 dmemRel (.var 0) (.var 3) (.var 2)) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call4 dscopedFormulaRow (.var 3) (.var 4) (.var 0) (.var 1))))))))

def dnativeFormulaSetCertificate : MacroFormula 2 :=
  (allLt (.var 1) (mImp (call2 dbitDef (.var 0) (.var 2)) (.exLt (.var 1) (.exLt (.var 2) (call4 dscopedFormulaCertificate (.var 1) (.var 0) .zero (.var 2))))))

end ATPortableBounded.SlotDictionary
