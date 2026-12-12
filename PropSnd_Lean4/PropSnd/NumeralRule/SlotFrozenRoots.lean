import PropSnd.NumeralRule.SlotFrozenSyntax
import PropSnd.NumeralRule.SlotDictionarySources

namespace ATPortableBounded.SlotDictionary.Frozen
open ATPortableBounded.SlotDictionary

def tuple : List T → Quotation
  | [] => .lit 0
  | a :: xs => .succ (.pair a.quote (tuple xs))

inductive R where
  | const (f : F)
  | sigma
  | pi
  | subst (f : R) (v : List T)
  | conj (a b : R)
  | disj (a b : R)
  | neg (a : R)
  | all (a : R)
  | exs (a : R)

def R.recipe : R → Recipe
  | .const f => .const f.quote
  | .sigma => .sigma
  | .pi => .pi
  | .subst r v => .subst r.recipe (tuple v)
  | .conj a b => .conj a.recipe b.recipe
  | .disj a b => .disj a.recipe b.recipe
  | .neg a => .neg a.recipe
  | .all a => .all a.recipe
  | .exs a => .exs a.recipe

def asTemplate : Quotation → Template
  | .lit k => .lit k
  | .succ a => .succ (asTemplate a)
  | .pair a b => .pair (asTemplate a) (asTemplate b)

structure Roots where
  minus : List F
  startS : F
  startP : F
  templateS : F
  templateP : F
  nth : F
  numeral : F
  len : F
  prov : R
  sub : R

def Roots.slot (r : Roots) : Nat → Template
  | 0 => .numeralCode (asTemplate r.nth.quote)
  | 1 => .numeralCode (asTemplate r.numeral.quote)
  | 2 => .numeralCode (asTemplate r.len.quote)
  | 3 => .fourth
  | _ => .numeralCode (.lit 0)

def Roots.sources (r : Roots) : Sources where
  minus := r.minus.map F.quote
  start := .pair r.startS.quote r.startP.quote
  sigma := r.templateS.plan r.slot
  pi := r.templateP.plan r.slot
  prov := r.prov.recipe
  sub := r.sub.recipe

end ATPortableBounded.SlotDictionary.Frozen
