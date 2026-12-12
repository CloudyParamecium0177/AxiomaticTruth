import PropSnd.NumeralRule.SlotFrozenDataFinal

namespace ATPortableBounded.SlotDictionary.Frozen.Data
open ATPortableBounded.DirectRow

/-- The actual matrix at the original witness (w,d,p), with arbitrary
proof-row body. The bounds need not be standard. -/
def outerMatrix (row : MacroFormula 3) : MacroFormula 3 :=
  .exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one)
    (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0))
      (.conj (call2 dbitDef (.var 3) (.var 1))
        (.conj (.exLt (.var 0)
          (.conj (call2 dfstIdxDef (.var 0) (.var 4))
            (call3 dinsertDef (.var 0) (.var 5) .zero)))
          (allLt (.var 1) (mImp (call2 dbitDef (.var 0) (.var 2))
            (.exLt (.var 1) (call3 row (.var 0) (.var 1) (.var 3)))))))))

def outerMarker (row : MacroFormula 3) : MacroFormula 1 :=
  .exLt (.add (.var 0) .one) (.exLt (.add (.var 1) .one)
    (.conj (call3 dpairDef (.var 2) (.var 1) (.var 0))
      (call3 (outerMatrix row) (.var 0) (.var 1) (dnat 13))))

/-- One closed, standard, bounded arithmetic tree with a single input
slot, before any local arithmetic-language embedding. -/
def chosenMarker : Formula 1 := (outerMarker (shell chosen.leaves)).expand

end ATPortableBounded.SlotDictionary.Frozen.Data
