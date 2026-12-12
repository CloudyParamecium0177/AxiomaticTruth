import PropSnd.NumeralRule.PortableDirectRowShell

namespace ATPortableBounded.SlotDictionary
open ATPortableBounded ATPortableBounded.DirectRow

def dnat : Nat → Term n
  | 0 => .zero
  | 1 => .one
  | k+2 => .add (dnat (k+1)) .one

def allLt (t : Term n) (a : MacroFormula (n+1)) : MacroFormula n := .neg (.exLt t (.neg a))
def mImp (a b : MacroFormula n) : MacroFormula n := .neg (.conj a (.neg b))
def mIff (a b : MacroFormula n) : MacroFormula n := .conj (mImp a b) (mImp b a)
def call7 (f : MacroFormula 7) (a b c d e g h : Term n) : MacroFormula n :=
  .call f (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (Fin.cases g (Fin.cases h Fin.elim0)))))))

def dpairDef : MacroFormula 3 :=
  (rowOr (.conj (.atom (.less (.var 1) (.var 2))) (.atom (.eq (.var 0) (.add (.mul (.var 2) (.var 2)) (.var 1))))) (.conj (.neg (.atom (.less (.var 1) (.var 2)))) (.atom (.eq (.var 0) (.add (.add (.mul (.var 1) (.var 1)) (.var 1)) (.var 2))))))

def dpair₄Def : MacroFormula 5 :=
  (.exLt (.add (.var 0) .one) (.exLt (.add (.var 0) .one) (.conj (call3 dpairDef (.var 2) (.var 3) (.var 1)) (.conj (call3 dpairDef (.var 1) (.var 4) (.var 0)) (call3 dpairDef (.var 0) (.var 5) (.var 6))))))

def dallIntroGraph : MacroFormula 4 :=
  (.exLt (.var 0) (.conj (call5 dpair₄Def (.var 0) (.var 2) (dnat 4) (.var 3) (.var 4)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dpair₅Def : MacroFormula 6 :=
  (.exLt (.add (.var 0) .one) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 0) .one) (.conj (call3 dpairDef (.var 3) (.var 4) (.var 2)) (.conj (call3 dpairDef (.var 2) (.var 5) (.var 1)) (.conj (call3 dpairDef (.var 1) (.var 6) (.var 0)) (call3 dpairDef (.var 0) (.var 7) (.var 8))))))))

def dpair₆Def : MacroFormula 7 :=
  (.exLt (.add (.var 0) .one) (.conj (call6 dpair₅Def (.var 0) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) (call3 dpairDef (.var 1) (.var 2) (.var 0))))

def dandIntroGraph : MacroFormula 6 :=
  (.exLt (.var 0) (.conj (call7 dpair₆Def (.var 0) (.var 2) (dnat 2) (.var 3) (.var 4) (.var 5) (.var 6)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dpair₃Def : MacroFormula 4 :=
  (.exLt (.add (.var 0) .one) (.conj (call3 dpairDef (.var 1) (.var 2) (.var 0)) (call3 dpairDef (.var 0) (.var 3) (.var 4))))

def daxLGraph : MacroFormula 3 :=
  (.exLt (.var 0) (.conj (call4 dpair₃Def (.var 0) (.var 2) .zero (.var 3)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def daxmGraph : MacroFormula 3 :=
  (.exLt (.var 0) (.conj (call4 dpair₃Def (.var 0) (.var 2) (dnat 9) (.var 3)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dcutRuleGraph : MacroFormula 5 :=
  (.exLt (.var 0) (.conj (call6 dpair₅Def (.var 0) (.var 2) (dnat 8) (.var 3) (.var 4) (.var 5)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dexsIntroGraph : MacroFormula 5 :=
  (.exLt (.var 0) (.conj (call6 dpair₅Def (.var 0) (.var 2) (dnat 5) (.var 3) (.var 4) (.var 5)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dorIntroGraph : MacroFormula 5 :=
  (.exLt (.var 0) (.conj (call6 dpair₅Def (.var 0) (.var 2) (dnat 3) (.var 3) (.var 4) (.var 5)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dqqAllDef : MacroFormula 2 :=
  (.exLt (.var 0) (.conj (call3 dpairDef (.var 0) (dnat 6) (.var 2)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dqqAndDef : MacroFormula 3 :=
  (.exLt (.var 0) (.conj (call4 dpair₃Def (.var 0) (dnat 4) (.var 2) (.var 3)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dqqExsDef : MacroFormula 2 :=
  (.exLt (.var 0) (.conj (call3 dpairDef (.var 0) (dnat 7) (.var 2)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dqqOrDef : MacroFormula 3 :=
  (.exLt (.var 0) (.conj (call4 dpair₃Def (.var 0) (dnat 5) (.var 2) (.var 3)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dqqVerumDef : MacroFormula 1 :=
  (.exLt (.var 0) (.conj (call3 dpairDef (.var 0) (dnat 2) .zero) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dshiftRuleGraph : MacroFormula 3 :=
  (.exLt (.var 0) (.conj (call4 dpair₃Def (.var 0) (.var 2) (dnat 7) (.var 3)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dverumIntroGraph : MacroFormula 2 :=
  (.exLt (.var 0) (.conj (call4 dpair₃Def (.var 0) (.var 2) .one .zero) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dwkRuleGraph : MacroFormula 3 :=
  (.exLt (.var 0) (.conj (call4 dpair₃Def (.var 0) (.var 2) (dnat 6) (.var 3)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dqqRelDef : MacroFormula 4 :=
  (.exLt (.var 0) (.conj (call5 dpair₄Def (.var 0) .zero (.var 2) (.var 3) (.var 4)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dqqNRelDef : MacroFormula 4 :=
  (.exLt (.var 0) (.conj (call5 dpair₄Def (.var 0) .one (.var 2) (.var 3) (.var 4)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dqqFalsumDef : MacroFormula 1 :=
  (.exLt (.var 0) (.conj (call3 dpairDef (.var 0) (dnat 3) .zero) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dqqFuncDef : MacroFormula 4 :=
  (.exLt (.var 0) (.conj (call3 dpairDef (.var 0) (.var 3) (.var 4)) (.exLt (.var 1) (.conj (call3 dpairDef (.var 0) (.var 3) (.var 1)) (.exLt (.var 2) (.conj (call3 dpairDef (.var 0) (dnat 2) (.var 1)) (.atom (.eq (.var 3) (.add (.var 0) .one)))))))))

def dqqFvarDef : MacroFormula 2 :=
  (.exLt (.var 0) (.conj (call3 dpairDef (.var 0) .one (.var 2)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dqqBvarDef : MacroFormula 2 :=
  (.exLt (.var 0) (.conj (call3 dpairDef (.var 0) .zero (.var 2)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

def dadjoinDef : MacroFormula 3 :=
  (.exLt (.var 0) (.conj (call3 dpairDef (.var 0) (.var 2) (.var 3)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))

end ATPortableBounded.SlotDictionary
