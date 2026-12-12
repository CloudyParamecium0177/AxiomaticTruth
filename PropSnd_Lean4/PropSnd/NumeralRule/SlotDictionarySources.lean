import PropSnd.NumeralRule.SlotDictionaryLiteral
import PropSnd.NumeralRule.SlotDictionaryInd
import PropSnd.NumeralRule.SlotDictionaryRow

namespace ATPortableBounded.SlotDictionary
open ATPortableBounded ATPortableBounded.DirectRow

/-- Data only: six literal syntax trees, no predicates or truth oracles.
No witness indices, proof identifiers or computation budgets live here. -/
structure Sources where
  minus : List Quotation
  start : Quotation
  sigma : Template
  pi : Template
  prov : Recipe
  sub : Recipe

def Sources.paAxiom (s : Sources) : MacroFormula 2 :=
  (rowOr (call1 (quoteList s.minus) (.var 1)) (call2 dnativePAInductionCertificate (.var 0) (.var 1)))

def Sources.paRow (s : Sources) : MacroFormula 3 := shell (concreteLeaves s.paAxiom)

def Sources.paMatrix (s : Sources) : MacroFormula 3 :=
  (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (.conj (call2 dbitDef (.var 3) (.var 1)) (.conj (.exLt (.var 0) (.conj (call2 dfstIdxDef (.var 0) (.var 4)) (call3 dinsertDef (.var 0) (.var 5) .zero))) (allLt (.var 1) (mImp (call2 dbitDef (.var 0) (.var 2)) (.exLt (.var 1) (call3 s.paRow (.var 0) (.var 1) (.var 3))))))))))

def Sources.paInstance (s : Sources) : MacroFormula 3 :=
  (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 2) (.conj (call4 dscopedFormulaCertificate (.var 1) (.var 0) (.var 2) (.var 4)) (.exLt (.var 3) (.exLt (.var 4) (.exLt (.var 5) (.exLt (.var 6) (.conj (call6 dnativeSingleNumeralSubst (.var 3) (.var 2) (.var 1) (.var 9) (.var 8) (.var 0)) (.exLt (.var 7) (.exLt (.var 8) (call3 s.paMatrix (.var 0) (.var 1) (.var 2)))))))))))))

def Sources.stepParam (s : Sources) : MacroFormula 5 :=
  (.exLt (.add (.var 2) .one) (.exLt (.add (.var 3) .one) (.conj (call3 dpairDef (.var 4) (.var 1) (.var 0)) (.exLt (.var 2) (.conj (call4 s.prov.graph (.var 3) (.var 0) (.var 2) (.var 1)) (call7 dstageOutputs (.var 3) (.var 0) (.var 2) (.var 1) (.var 6) (.var 7) (.var 4)))))))

def Sources.step (s : Sources) : MacroFormula 3 :=
  (.exLt (.var 0) (.exLt (.var 1) (.conj (call2 (Template.graph s.sub s.sigma) (.var 2) (.var 1)) (.conj (call2 (Template.graph s.sub s.pi) (.var 2) (.var 0)) (call5 s.stepParam (.var 2) (.var 3) (.var 4) (.var 1) (.var 0))))))

def Sources.traceRow (s : Sources) : MacroFormula 4 :=
  (rowOr (.conj (.atom (.eq (.var 2) .zero)) (call1 s.start.graph (.var 3))) (.exLt (.var 2) (.conj (.atom (.eq (.var 3) (.add (.var 0) .one))) (.exLt (.var 1) (.conj (call3 dmemRel (.var 2) (.var 1) (.var 0)) (call3 s.step (.var 3) (.var 5) (.var 0)))))))

def Sources.trace (s : Sources) : MacroFormula 4 :=
  (.conj (.exLt (.var 0) (.conj (call3 dmemRel (.var 1) (.var 3) (.var 0)) (call2 dpi₁Def (.var 4) (.var 0)))) (allLt (.var 0) (mImp (call2 dbitDef (.var 0) (.var 1)) (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call4 s.traceRow (.var 3) (.var 4) (.var 1) (.var 0))))))))

def Sources.packed (s : Sources) : MacroFormula 3 :=
  (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0)) (call4 s.trace (.var 1) (.var 0) (.var 3) (.var 4)))))

def Sources.stageWitness (s : Sources) : MacroFormula 2 :=
  (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.exLt (.add (.var 2) .one) (.exLt (.add (.var 3) .one) (.conj (call5 dpair₄Def (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)) (.conj (call3 s.packed (.var 1) (.var 3) (.var 2)) (call3 s.paInstance (.var 0) (.var 2) (.var 5))))))))

def Sources.axiomTest (s : Sources) : MacroFormula 2 :=
  (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 3) (.conj (call3 dqqAndDef (.var 4) (.var 1) (.var 0)) (.conj (call3 dnativePaddingCertificate (.var 3) (.var 2) (.var 0)) (call2 s.stageWitness (.var 2) (.var 1)))))))


def Sources.leaves (s : Sources) : Leaves := concreteLeaves s.axiomTest

end ATPortableBounded.SlotDictionary
