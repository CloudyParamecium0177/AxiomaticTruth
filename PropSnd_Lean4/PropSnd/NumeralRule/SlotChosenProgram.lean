import PropSnd.NumeralRule.SlotDictionaryProgram
import PropSnd.NumeralRule.SlotFrozenDataFinal

namespace PropSnd.NumeralRule.SlotDirectCutoff
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
open ATPortableBounded.SlotDictionary.Frozen.Data
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic

/-- The fixed 27-leaf Slot checker. There are no source, graph or
certificate parameters, even on nonstandard inputs. -/
def chosenTest : Program := dictionaryTest chosen

attribute [local irreducible] chosen Sources.leaves shell dictionaryTest

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem chosenTest_packed (d S B : V) :
    chosenTest.eval ⟪d,⟪S,B⟫⟫ = 1 ↔
      d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
        ∀ i ∈ S, ∃ K < B, (shell chosen.leaves).holds ![K,i,S] :=
  dictionaryTest_packed chosen d S B

theorem chosenTest_exact (x : V) :
    chosenTest.eval x = 1 ↔ dictionaryHit chosen x :=
  dictionaryTest_exact chosen x

theorem chosenTest_least (n j : V) :
    (BoundedCutoff.inclusive chosenTest).eval n = j+1 ↔
      j ≤ n ∧ dictionaryHit chosen j ∧ ∀ i < j, ¬ dictionaryHit chosen i :=
  dictionaryTest_least chosen n j

theorem chosenTest_native (x : ℕ) :
    Native.run chosenTest x = 1 ↔ dictionaryHit chosen x :=
  dictionaryTest_native chosen x

theorem chosenTest_pr : Primrec (Native.run chosenTest) :=
  dictionaryTest_pr chosen

#print axioms chosenTest_packed
#print axioms chosenTest_exact
#print axioms chosenTest_least
#print axioms chosenTest_native
#print axioms chosenTest_pr
end PropSnd.NumeralRule.SlotDirectCutoff
