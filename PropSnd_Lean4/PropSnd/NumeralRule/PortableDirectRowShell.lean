import PropSnd.NumeralRule.PortableBoundedMacro

/-! Direct proof-row shell. All bounds, formula arguments, ten logical
branches and the common sequent-format guard agree with the selected
certificate checker. Certificate leaves are called with typed arguments,
never copied by variable substitution. -/
namespace ATPortableBounded.DirectRow
open ATPortableBounded

structure Leaves where
  allIntroGraph : MacroFormula 4
  andIntroGraph : MacroFormula 6
  axLGraph : MacroFormula 3
  axiomCheck : MacroFormula 2
  axmGraph : MacroFormula 3
  bitSubsetDef : MacroFormula 2
  contextShiftCertificate : MacroFormula 3
  cutRuleGraph : MacroFormula 5
  exsIntroGraph : MacroFormula 5
  fstIdxDef : MacroFormula 2
  insertDef : MacroFormula 3
  memberLeaf : MacroFormula 2
  nativeFormulaSetCertificate : MacroFormula 2
  nativeFreeCertificate : MacroFormula 3
  nativeSingleTermSubst : MacroFormula 5
  negCertificate : MacroFormula 3
  orIntroGraph : MacroFormula 5
  qqAllDef : MacroFormula 2
  qqAndDef : MacroFormula 3
  qqExsDef : MacroFormula 2
  qqOrDef : MacroFormula 3
  qqVerumDef : MacroFormula 1
  scopedFormulaCertificate : MacroFormula 4
  scopedTermCertificate : MacroFormula 3
  shiftRuleGraph : MacroFormula 3
  verumIntroGraph : MacroFormula 2
  wkRuleGraph : MacroFormula 3

def rowOr (a b : MacroFormula n) : MacroFormula n := .neg (.conj (.neg a) (.neg b))

def call1 (f : MacroFormula 1) (t0 : Term n) : MacroFormula n := .call f (Fin.cases t0 Fin.elim0)

def call2 (f : MacroFormula 2) (t0 t1 : Term n) : MacroFormula n := .call f (Fin.cases t0 (Fin.cases t1 Fin.elim0))

def call3 (f : MacroFormula 3) (t0 t1 t2 : Term n) : MacroFormula n := .call f (Fin.cases t0 (Fin.cases t1 (Fin.cases t2 Fin.elim0)))

def call4 (f : MacroFormula 4) (t0 t1 t2 t3 : Term n) : MacroFormula n := .call f (Fin.cases t0 (Fin.cases t1 (Fin.cases t2 (Fin.cases t3 Fin.elim0))))

def call5 (f : MacroFormula 5) (t0 t1 t2 t3 t4 : Term n) : MacroFormula n := .call f (Fin.cases t0 (Fin.cases t1 (Fin.cases t2 (Fin.cases t3 (Fin.cases t4 Fin.elim0)))))

def call6 (f : MacroFormula 6) (t0 t1 t2 t3 t4 t5 : Term n) : MacroFormula n := .call f (Fin.cases t0 (Fin.cases t1 (Fin.cases t2 (Fin.cases t3 (Fin.cases t4 (Fin.cases t5 Fin.elim0))))))

def formatCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 0) (.conj (call2 L.fstIdxDef (.var 0) (.var 2)) (.exLt (.var 1) (call2 L.nativeFormulaSetCertificate (.var 0) (.var 1)))))

def axLCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 1) (.exLt (.var 2) (.conj (call3 L.axLGraph (.var 3) (.var 1) (.var 0)) (.conj (call2 L.memberLeaf (.var 0) (.var 1)) (.exLt (.var 2) (.conj (.exLt (.var 3) (call3 L.negCertificate (.var 0) (.var 2) (.var 1))) (call2 L.memberLeaf (.var 0) (.var 2))))))))

def verumCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 1) (.conj (call2 L.verumIntroGraph (.var 2) (.var 0)) (.exLt (.var 1) (.conj (call1 L.qqVerumDef (.var 0)) (call2 L.memberLeaf (.var 0) (.var 1))))))

def andIntroCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 5) (.conj (call6 L.andIntroGraph (.var 6) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) (.conj (.exLt (.var 5) (.conj (call3 L.qqAndDef (.var 0) (.var 4) (.var 3)) (call2 L.memberLeaf (.var 0) (.var 5)))) (.conj (.exLt (.var 5) (.conj (call2 L.fstIdxDef (.var 0) (.var 2)) (.conj (call3 L.insertDef (.var 0) (.var 4) (.var 5)) (call2 L.memberLeaf (.var 2) (.var 8))))) (.exLt (.var 5) (.conj (call2 L.fstIdxDef (.var 0) (.var 1)) (.conj (call3 L.insertDef (.var 0) (.var 3) (.var 5)) (call2 L.memberLeaf (.var 1) (.var 8)))))))))))))

def orIntroCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 4) (.conj (call5 L.orIntroGraph (.var 5) (.var 3) (.var 2) (.var 1) (.var 0)) (.conj (.exLt (.var 4) (.conj (call3 L.qqOrDef (.var 0) (.var 3) (.var 2)) (call2 L.memberLeaf (.var 0) (.var 4)))) (.exLt (.var 4) (.conj (call2 L.fstIdxDef (.var 0) (.var 1)) (.exLt (.var 5) (.conj (call3 L.insertDef (.var 0) (.var 3) (.var 5)) (.conj (call3 L.insertDef (.var 1) (.var 4) (.var 0)) (call2 L.memberLeaf (.var 2) (.var 8)))))))))))))

def allIntroCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 3) (.conj (call4 L.allIntroGraph (.var 4) (.var 2) (.var 1) (.var 0)) (.conj (.exLt (.var 3) (.conj (call2 L.qqAllDef (.var 0) (.var 2)) (call2 L.memberLeaf (.var 0) (.var 3)))) (.exLt (.var 3) (.conj (call2 L.fstIdxDef (.var 0) (.var 1)) (.exLt (.var 4) (.conj (.exLt (.var 5) (call3 L.nativeFreeCertificate (.var 0) (.var 4) (.var 1))) (.exLt (.var 5) (.conj (.exLt (.var 6) (call3 L.contextShiftCertificate (.var 0) (.var 6) (.var 1))) (.conj (call3 L.insertDef (.var 2) (.var 1) (.var 0)) (call2 L.memberLeaf (.var 3) (.var 8))))))))))))))

def exsIntroCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 4) (.conj (call5 L.exsIntroGraph (.var 5) (.var 3) (.var 2) (.var 1) (.var 0)) (.conj (.exLt (.var 4) (.conj (call2 L.qqExsDef (.var 0) (.var 3)) (call2 L.memberLeaf (.var 0) (.var 4)))) (.conj (.exLt (.var 4) (call3 L.scopedTermCertificate (.var 0) .zero (.var 2))) (.exLt (.var 4) (.conj (call2 L.fstIdxDef (.var 0) (.var 1)) (.exLt (.var 5) (.conj (.exLt (.var 6) (.exLt (.var 7) (call5 L.nativeSingleTermSubst (.var 1) (.var 0) (.var 5) (.var 6) (.var 2)))) (.conj (call3 L.insertDef (.var 1) (.var 0) (.var 5)) (call2 L.memberLeaf (.var 2) (.var 8))))))))))))))

def weakCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 1) (.exLt (.var 2) (.conj (call3 L.wkRuleGraph (.var 3) (.var 1) (.var 0)) (.exLt (.var 2) (.conj (call2 L.fstIdxDef (.var 0) (.var 1)) (.conj (call2 L.bitSubsetDef (.var 0) (.var 2)) (call2 L.memberLeaf (.var 1) (.var 5))))))))

def shiftCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 1) (.exLt (.var 2) (.conj (call3 L.shiftRuleGraph (.var 3) (.var 1) (.var 0)) (.exLt (.var 2) (.conj (call2 L.fstIdxDef (.var 0) (.var 1)) (.conj (.exLt (.var 3) (call2 L.nativeFormulaSetCertificate (.var 0) (.var 1))) (.conj (.exLt (.var 3) (call3 L.contextShiftCertificate (.var 0) (.var 1) (.var 3))) (call2 L.memberLeaf (.var 1) (.var 5)))))))))

def cutCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 3) (.exLt (.var 4) (.conj (call5 L.cutRuleGraph (.var 5) (.var 3) (.var 2) (.var 1) (.var 0)) (.conj (.exLt (.var 4) (.exLt (.var 5) (call4 L.scopedFormulaCertificate (.var 1) (.var 0) .zero (.var 4)))) (.conj (.exLt (.var 4) (.conj (call2 L.fstIdxDef (.var 0) (.var 2)) (.conj (call3 L.insertDef (.var 0) (.var 3) (.var 4)) (call2 L.memberLeaf (.var 2) (.var 7))))) (.exLt (.var 4) (.conj (call2 L.fstIdxDef (.var 0) (.var 1)) (.exLt (.var 5) (.conj (.exLt (.var 6) (call3 L.negCertificate (.var 0) (.var 5) (.var 1))) (.conj (call3 L.insertDef (.var 1) (.var 0) (.var 5)) (call2 L.memberLeaf (.var 2) (.var 8))))))))))))))

def axiomCase (L : Leaves) : MacroFormula 3 :=
  (.exLt (.var 1) (.exLt (.var 2) (.conj (call3 L.axmGraph (.var 3) (.var 1) (.var 0)) (.conj (call2 L.memberLeaf (.var 0) (.var 1)) (.exLt (.var 2) (call2 L.axiomCheck (.var 0) (.var 1)))))))

def shell (L : Leaves) : MacroFormula 3 :=
  .conj (formatCase L) (rowOr (axLCase L) (rowOr (verumCase L) (rowOr (andIntroCase L) (rowOr (orIntroCase L) (rowOr (allIntroCase L) (rowOr (exsIntroCase L) (rowOr (weakCase L) (rowOr (shiftCase L) (rowOr (cutCase L) (axiomCase L))))))))))

end ATPortableBounded.DirectRow
