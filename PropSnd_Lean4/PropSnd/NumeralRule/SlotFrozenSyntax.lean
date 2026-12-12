import PropSnd.NumeralRule.SlotDictionaryLiteral

namespace ATPortableBounded.SlotDictionary.Frozen
open ATPortableBounded.SlotDictionary

/-- Literal arithmetic syntax. Bound indices are de Bruijn numbers; the
only free indices retained are the four external slots of a template. -/
inductive T where
  | bv (i : Nat)
  | fv (x : Nat)
  | zero
  | one
  | add (a b : T)
  | mul (a b : T)

inductive F where
  | top
  | bot
  | atom (neg lt : Bool) (a b : T)
  | conj (a b : F)
  | disj (a b : F)
  | all (a : F)
  | exs (a : F)

def T.sub (v : Nat → T) : T → T
  | .bv i => v i
  | .fv x => .fv x
  | .zero => .zero
  | .one => .one
  | .add a b => .add (a.sub v) (b.sub v)
  | .mul a b => .mul (a.sub v) (b.sub v)

def up (v : Nat → T) : Nat → T
  | 0 => .bv 0
  | i+1 => (v i).sub (fun j => .bv (j+1))

def F.sub (v : Nat → T) : F → F
  | .top => .top
  | .bot => .bot
  | .atom neg lt a b => .atom neg lt (a.sub v) (b.sub v)
  | .conj a b => .conj (a.sub v) (b.sub v)
  | .disj a b => .disj (a.sub v) (b.sub v)
  | .all a => .all (a.sub (up v))
  | .exs a => .exs (a.sub (up v))

def F.neg : F → F
  | .top => .bot
  | .bot => .top
  | .atom n l a b => .atom (!n) l a b
  | .conj a b => .disj a.neg b.neg
  | .disj a b => .conj a.neg b.neg
  | .all a => .exs a.neg
  | .exs a => .all a.neg

def F.applyList (v : List T) (f : F) : F :=
  f.sub (fun i => v[i]?.getD .zero)

def T.quote : T → Quotation
  | .bv i => .succ (.pair (.lit 0) (.lit i))
  | .fv x => .lit x
  | .zero => .succ (.pair (.lit 2) (.pair (.lit 0) (.pair (.lit 0) (.lit 0))))
  | .one => .succ (.pair (.lit 2) (.pair (.lit 0) (.pair (.lit 1) (.lit 0))))
  | .add a b => .succ (.pair (.lit 2) (.pair (.lit 2) (.pair (.lit 0)
      (.succ (.pair a.quote (.succ (.pair b.quote (.lit 0))))))))
  | .mul a b => .succ (.pair (.lit 2) (.pair (.lit 2) (.pair (.lit 1)
      (.succ (.pair a.quote (.succ (.pair b.quote (.lit 0))))))))

def F.quote : F → Quotation
  | .top => .succ (.pair (.lit 2) (.lit 0))
  | .bot => .succ (.pair (.lit 3) (.lit 0))
  | .atom neg lt a b => .succ (.pair (.lit neg.toNat) (.pair (.lit 2) (.pair (.lit lt.toNat)
      (.succ (.pair a.quote (.succ (.pair b.quote (.lit 0))))))))
  | .conj a b => .succ (.pair (.lit 4) (.pair a.quote b.quote))
  | .disj a b => .succ (.pair (.lit 5) (.pair a.quote b.quote))
  | .all a => .succ (.pair (.lit 6) a.quote)
  | .exs a => .succ (.pair (.lit 7) a.quote)

def T.plan (h : Nat → Template) : T → Template
  | .bv i => .succ (.pair (.lit 0) (.lit i))
  | .fv x => h x
  | .zero => .succ (.pair (.lit 2) (.pair (.lit 0) (.pair (.lit 0) (.lit 0))))
  | .one => .succ (.pair (.lit 2) (.pair (.lit 0) (.pair (.lit 1) (.lit 0))))
  | .add a b => .succ (.pair (.lit 2) (.pair (.lit 2) (.pair (.lit 0)
      (.succ (.pair (a.plan h) (.succ (.pair (b.plan h) (.lit 0))))))))
  | .mul a b => .succ (.pair (.lit 2) (.pair (.lit 2) (.pair (.lit 1)
      (.succ (.pair (a.plan h) (.succ (.pair (b.plan h) (.lit 0))))))))

def F.plan (h : Nat → Template) : F → Template
  | .top => .succ (.pair (.lit 2) (.lit 0))
  | .bot => .succ (.pair (.lit 3) (.lit 0))
  | .atom neg lt a b => .succ (.pair (.lit neg.toNat) (.pair (.lit 2) (.pair (.lit lt.toNat)
      (.succ (.pair (a.plan h) (.succ (.pair (b.plan h) (.lit 0))))))))
  | .conj a b => .succ (.pair (.lit 4) (.pair (a.plan h) (b.plan h)))
  | .disj a b => .succ (.pair (.lit 5) (.pair (a.plan h) (b.plan h)))
  | .all a => .succ (.pair (.lit 6) (a.plan h))
  | .exs a => .succ (.pair (.lit 7) (a.plan h))

end ATPortableBounded.SlotDictionary.Frozen
