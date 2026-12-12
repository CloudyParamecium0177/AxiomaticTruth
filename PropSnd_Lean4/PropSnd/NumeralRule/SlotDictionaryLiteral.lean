import PropSnd.NumeralRule.SlotDictionaryAux

namespace ATPortableBounded.SlotDictionary
open ATPortableBounded ATPortableBounded.DirectRow

/-- Pure, first-order descriptions of the literal quotation nodes. The
templates are kept as trees, not expanded into Gödel numerals. -/
inductive Quotation where
  | lit (k : Nat)
  | succ (a : Quotation)
  | pair (a b : Quotation)

def Quotation.graph : Quotation → MacroFormula 1
  | .lit k => .atom (.eq (.var 0) (dnat k))
  | .succ a => (.exLt (.var 0) (.conj (call1 a.graph (.var 0)) (.atom (.eq (.var 1) (.add (.var 0) .one)))))
  | .pair a b => (.exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one) (.conj (call1 a.graph (.var 1)) (.conj (call1 b.graph (.var 0)) (call3 dpairDef (.var 2) (.var 1) (.var 0))))))

def quoteList : List Quotation → MacroFormula 1
  | [] => .neg (.atom (.eq .zero .zero))
  | a::as => rowOr a.graph (quoteList as)

inductive Recipe where
  | const (t : Quotation)
  | sigma
  | pi
  | subst (f : Recipe) (v : Quotation)
  | conj (f g : Recipe)
  | disj (f g : Recipe)
  | neg (f : Recipe)
  | all (f : Recipe)
  | exs (f : Recipe)

def Recipe.graph : Recipe → MacroFormula 4
  | .const f => (call1 f.graph (.var 1))
  | .sigma => (.atom (.eq (.var 1) (.var 2)))
  | .pi => (.atom (.eq (.var 1) (.var 3)))
  | .subst f v => (.exLt (.var 0) (.exLt (.var 1) (.exLt (.var 2) (.exLt (.var 1) (.conj (call4 f.graph (.var 4) (.var 3) (.var 6) (.var 7)) (.conj (call1 v.graph (.var 0)) (call5 dsubstCertificate (.var 2) (.var 1) (.var 0) (.var 3) (.var 5))))))))
  | .conj f g => (.exLt (.var 0) (.exLt (.var 1) (.conj (call4 f.graph (.var 2) (.var 1) (.var 4) (.var 5)) (.conj (call4 g.graph (.var 2) (.var 0) (.var 4) (.var 5)) (call3 dqqAndDef (.var 3) (.var 1) (.var 0))))))
  | .disj f g => (.exLt (.var 0) (.exLt (.var 1) (.conj (call4 f.graph (.var 2) (.var 1) (.var 4) (.var 5)) (.conj (call4 g.graph (.var 2) (.var 0) (.var 4) (.var 5)) (call3 dqqOrDef (.var 3) (.var 1) (.var 0))))))
  | .neg f => (.exLt (.var 0) (.exLt (.var 1) (.conj (call4 f.graph (.var 2) (.var 1) (.var 4) (.var 5)) (call3 dnegCertificate (.var 0) (.var 1) (.var 3)))))
  | .all f => (.exLt (.var 0) (.conj (call4 f.graph (.var 1) (.var 0) (.var 3) (.var 4)) (call2 dqqAllDef (.var 2) (.var 0))))
  | .exs f => (.exLt (.var 0) (.conj (call4 f.graph (.var 1) (.var 0) (.var 3) (.var 4)) (call2 dqqExsDef (.var 2) (.var 0))))

def fourthSeed (sub : Recipe) : MacroFormula 2 :=
  (.exLt (.var 0) (.conj (call1 dqqVerumDef (.var 0)) (call4 sub.graph (.var 1) (.var 2) (.var 0) (.var 0))))

def fourthCode (sub : Recipe) : MacroFormula 2 :=
  (.exLt (.var 0) (.exLt (.var 1) (.conj (call2 (fourthSeed sub) (.var 2) (.var 1)) (call3 dnativeNumeralCertificate (.var 0) (.var 1) (.var 3)))))

inductive Template where
  | fourth
  | lit (k : Nat)
  | succ (a : Template)
  | pair (a b : Template)
  | numeralCode (a : Template)

def Template.graph (sub : Recipe) : Template → MacroFormula 2
  | .fourth => fourthCode sub
  | .lit k => .atom (.eq (.var 1) (dnat k))
  | .succ a => (.exLt (.var 0) (.conj (call2 (Template.graph sub a) (.var 1) (.var 0)) (.atom (.eq (.var 2) (.add (.var 0) .one)))))
  | .pair a b => (.exLt (.var 0) (.exLt (.var 1) (.conj (call2 (Template.graph sub a) (.var 2) (.var 1)) (.conj (call2 (Template.graph sub b) (.var 2) (.var 0)) (call3 dpairDef (.var 3) (.var 1) (.var 0))))))
  | .numeralCode a => (.exLt (.var 0) (.exLt (.var 1) (.conj (call2 (Template.graph sub a) (.var 2) (.var 1)) (call3 dnativeNumeralCertificate (.var 0) (.var 1) (.var 3)))))

end ATPortableBounded.SlotDictionary
