import PropSnd.NumeralRule.SlotDictionaryTags

namespace ATPortableBounded.SlotDictionary
open ATPortableBounded ATPortableBounded.DirectRow

def dpi₁Def : MacroFormula 2 :=
  (.exLt (.add (.var 1) .one) (call3 dpairDef (.var 2) (.var 1) (.var 0)))

def dsubDef : MacroFormula 3 :=
  (.conj (mImp (.neg (.atom (.less (.var 1) (.var 2)))) (.atom (.eq (.var 1) (.add (.var 2) (.var 0))))) (mImp (.atom (.less (.var 1) (.var 2))) (.atom (.eq (.var 0) .zero))))

def dfstIdxDef : MacroFormula 2 :=
  (.exLt (.add (.var 1) .one) (.conj (call3 dsubDef (.var 0) (.var 2) .one) (call2 dpi₁Def (.var 1) (.var 0))))

def ddivDef : MacroFormula 3 :=
  (.conj (mImp (.atom (.less .zero (.var 2))) (.conj (.neg (.atom (.less (.var 1) (.mul (.var 2) (.var 0))))) (.atom (.less (.var 1) (.mul (.var 2) (.add (.var 0) .one)))))) (mImp (.atom (.eq (.var 2) .zero)) (.atom (.eq (.var 0) .zero))))

def dremDef : MacroFormula 3 :=
  (.exLt (.add (.var 1) .one) (.conj (call3 ddivDef (.var 0) (.var 2) (.var 3)) (call3 dsubDef (.var 1) (.var 2) (.mul (.var 3) (.var 0)))))

def dextDef : MacroFormula 3 :=
  (.exLt (.add (.var 2) .one) (.conj (call3 ddivDef (.var 0) (.var 3) (.var 2)) (call3 dremDef (.var 1) (.var 0) (.var 2))))

def ddvd : MacroFormula 2 :=
  (.exLt (.add (.var 1) .one) (.atom (.eq (.var 2) (.mul (.var 1) (.var 0)))))

def dlenbitDef : MacroFormula 2 :=
  (.exLt (.add (.var 1) .one) (.conj (call3 ddivDef (.var 0) (.var 2) (.var 1)) (.neg (call2 ddvd (dnat 2) (.var 0)))))

def dpow2Def : MacroFormula 1 :=
  (.conj (.atom (.less .zero (.var 0))) (allLt (.add (.var 0) .one) (mImp (.atom (.less .one (.var 0))) (mImp (call2 ddvd (.var 0) (.var 1)) (call2 ddvd (dnat 2) (.var 0))))))

def dsqrtDef : MacroFormula 2 :=
  (.conj (.neg (.atom (.less (.var 1) (.mul (.var 0) (.var 0))))) (.atom (.less (.var 1) (.mul (.add (.var 0) .one) (.add (.var 0) .one)))))

def dsppow2Def : MacroFormula 1 :=
  (.conj (.neg (call2 dlenbitDef .one (.var 0))) (.conj (call2 dlenbitDef (dnat 2) (.var 0)) (allLt (.add (.var 0) .one) (mImp (call1 dpow2Def (.var 0)) (mImp (.atom (.less (dnat 2) (.var 0))) (mIff (call2 dlenbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.conj (call2 dsqrtDef (.var 0) (.var 1)) (.conj (.atom (.eq (.mul (.var 0) (.var 0)) (.var 1))) (call2 dlenbitDef (.var 0) (.var 2)))))))))))

def dppow2Def : MacroFormula 1 :=
  (.conj (call1 dpow2Def (.var 0)) (.exLt (.mul (dnat 2) (.var 0)) (.conj (call1 dsppow2Def (.var 0)) (call2 dlenbitDef (.var 1) (.var 0)))))

def dExpSequence : MacroFormula 3 :=
  (allLt (.add (.var 0) .one) (mImp (.neg (.atom (.eq (.var 0) (dnat 2)))) (mImp (call1 dppow2Def (.var 0)) (rowOr (.conj (.exLt (.add (.var 2) .one) (.conj (call3 dextDef (.var 0) (.var 1) (.var 3)) (call3 dextDef (.mul (dnat 2) (.var 0)) (.mul (.var 1) (.var 1)) (.var 3)))) (.exLt (.add (.var 3) .one) (.conj (call3 dextDef (.var 0) (.var 1) (.var 4)) (call3 dextDef (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)) (.var 4))))) (.conj (.exLt (.add (.var 2) .one) (.conj (call3 dextDef (.var 0) (.var 1) (.var 3)) (call3 dextDef (.add (.mul (dnat 2) (.var 0)) .one) (.mul (.var 1) (.var 1)) (.var 3)))) (.exLt (.add (.var 3) .one) (.conj (call3 dextDef (.var 0) (.var 1) (.var 4)) (call3 dextDef (.mul (dnat 2) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)) (.var 4)))))))))

def dexponentialDef : MacroFormula 2 :=
  (rowOr (.conj (.atom (.eq (.var 0) .zero)) (.atom (.eq (.var 1) .one))) (.exLt (.add (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1))) .one) (.exLt (.add (.mul (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 2))) .one) (.conj (.conj (call3 dextDef .one (dnat 4) (.var 1)) (call3 dextDef (dnat 2) (dnat 4) (.var 0))) (.conj (call3 dExpSequence (.var 3) (.var 1) (.var 0)) (.exLt (.add (.mul (.var 3) (.var 3)) .one) (.conj (.neg (.atom (.eq (.var 0) (dnat 2)))) (.conj (call1 dppow2Def (.var 0)) (.conj (call3 dextDef (.var 3) (.var 0) (.var 2)) (call3 dextDef (.var 4) (.var 0) (.var 1)))))))))))

def dexpDef : MacroFormula 2 :=
  (call2 dexponentialDef (.var 1) (.var 0))

def dbitDef : MacroFormula 2 :=
  (.exLt (.add (.var 1) .one) (.conj (call2 dexpDef (.var 0) (.var 1)) (call2 dlenbitDef (.var 0) (.var 2))))

def dinsertDef : MacroFormula 3 :=
  (rowOr (.conj (call2 dbitDef (.var 1) (.var 2)) (.atom (.eq (.var 0) (.var 2)))) (.conj (.neg (call2 dbitDef (.var 1) (.var 2))) (.exLt (.add (.var 0) .one) (.conj (call2 dexpDef (.var 0) (.var 2)) (.atom (.eq (.var 1) (.add (.var 3) (.var 0))))))))

def dbitSubsetDef : MacroFormula 2 :=
  (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (call2 dbitDef (.var 0) (.var 2))))

def dmemRel : MacroFormula 3 :=
  (.exLt (.add (.mul (.add (.add (.var 1) (.var 2)) .one) (.add (.add (.var 1) (.var 2)) .one)) .one) (.conj (call3 dpairDef (.var 0) (.var 2) (.var 3)) (call2 dbitDef (.var 0) (.var 1))))

def dmemRel₃ : MacroFormula 4 :=
  (.exLt (.add (.mul (.add (.add (.var 2) (.var 3)) .one) (.add (.add (.var 2) (.var 3)) .one)) .one) (.conj (call3 dpairDef (.var 0) (.var 3) (.var 4)) (.exLt (.add (.mul (.add (.add (.var 2) (.var 0)) .one) (.add (.add (.var 2) (.var 0)) .one)) .one) (.conj (call3 dpairDef (.var 0) (.var 3) (.var 1)) (call2 dbitDef (.var 0) (.var 2))))))

end ATPortableBounded.SlotDictionary
