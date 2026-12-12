import PropSnd.NumeralRule.SlotFrozenDataRecipes

namespace ATPortableBounded.SlotDictionary.Frozen.Data

set_option maxRecDepth 4096



def number : Nat → T
  | 0 => .zero
  | 1 => .one
  | n+2 => .add (number (n+1)) .one

/-- Literal shape of the compact quotation graph; not a semantic replacement. -/
def compactGraph : Quotation → F
  | .lit k => .atom false false (.bv 0) (number k)
  | .succ q => .exs (.conj (.atom false true (.bv 0) (.bv 1))
      (.conj (.applyList [.bv 0] (compactGraph q)) (.atom false false (.bv 1) (.add (.bv 0) .one))))
  | .pair q r => .exs (.conj (.atom false true (.bv 0) (.add (.bv 1) .one))
      (.exs (.conj (.atom false true (.bv 0) (.add (.bv 2) .one))
        (.conj (.applyList [.bv 1] (compactGraph q))
          (.conj (.applyList [.bv 0] (compactGraph r)) (.applyList [.bv 2,.bv 1,.bv 0] w137))))))

def compactList : List F → F
  | [] => .bot
  | a :: xs => .disj (.applyList [.bv 0] (compactGraph a.quote)) (.applyList [.bv 0] (compactList xs))

/-- Literals are kept as standard numbers and interpreted only by
the syntax constructor number, never by evaluating their giant unary trees. -/
def bodyWith (zeroCode succCode : Nat) : F :=
  .exs (.conj (.applyList [.bv 0,number zeroCode,.bv 2] w1509)
    (.exs (.conj (.applyList [.bv 0,number succCode,.bv 3] w1509)
      (.exs (.conj (.applyList [.bv 0,.bv 4,.bv 1] w2692)
        (.exs (.conj (.applyList [.bv 0,.bv 1] w833)
          (.exs (.conj (.applyList [.bv 0,.bv 6] w833)
            (.exs (.conj (.applyList [.bv 0,.bv 2,.bv 1] w2692)
              (.applyList [.bv 6,.bv 5,.bv 0] w2692))))))))))))

def indBodyLit : F := bodyWith 57 38877198225855817865531158779319873000933546555440524186149225496010955864986189757

end ATPortableBounded.SlotDictionary.Frozen.Data
