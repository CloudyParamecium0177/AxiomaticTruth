import PropSnd.NumeralRule.SlotFrozenDataInduction

namespace ATPortableBounded.SlotDictionary.Frozen.Data

/-- One literal source, not a parameter varying with the arithmetic structure. -/
def fixed : Roots where
  minus := minus
  startS := .disj (compactList minus) w3475
  startP := .disj (compactList minus) w3510
  templateS := w2760
  templateP := w2795
  nth := w444
  numeral := w500
  len := w568
  prov := prov
  sub := sub

def chosen : Sources := fixed.sources

end ATPortableBounded.SlotDictionary.Frozen.Data
