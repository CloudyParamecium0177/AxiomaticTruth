import PropSnd.NumeralRule.SlotDictionarySources
import PropSnd.NumeralRule.SlotDirectRowShellProgram

namespace PropSnd.NumeralRule.SlotDirectCutoff
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic

/-- No certificate graphs are parameters. The remaining cross-version data
are just the fixed standard syntax trees of the selected theory. -/
def dictionaryTest (s : Sources) : Program := test (rowProgram s.leaves)

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
theorem dictionaryTest_packed (s : Sources) (d S B : V) :
    (dictionaryTest s).eval ⟪d,⟪S,B⟫⟫ = 1 ↔
      d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
        ∀ i ∈ S, ∃ K < B, (shell s.leaves).holds ![K,i,S] :=
  test_rowShell_packed s.leaves d S B

def dictionaryHit (s : Sources) (x : V) : Prop :=
  let d := π₁ x
  let S := π₁ (π₂ x)
  let B := π₂ (π₂ x)
  d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
    ∀ i ∈ S, ∃ K < B, (shell s.leaves).holds ![K,i,S]

theorem dictionaryTest_exact (s : Sources) (x : V) :
    (dictionaryTest s).eval x = 1 ↔ dictionaryHit s x := by
  simp only [dictionaryTest,test_exact,rowsHold,dictionaryHit,rowProgram_packed]

theorem dictionaryTest_least (s : Sources) (n j : V) :
    (BoundedCutoff.inclusive (dictionaryTest s)).eval n = j+1 ↔
      j ≤ n ∧ dictionaryHit s j ∧ ∀ i < j, ¬ dictionaryHit s i := by
  simp only [BoundedCutoff.inclusive_least,ne_eq,dictionaryTest_exact]

theorem dictionaryTest_native (s : Sources) (x : ℕ) :
    Native.run (dictionaryTest s) x = 1 ↔ dictionaryHit s x := by
  rw [Native.run_correct,dictionaryTest_exact]

theorem dictionaryTest_pr (s : Sources) : Primrec (Native.run (dictionaryTest s)) :=
  Native.run_primrec _

#print axioms dictionaryTest_packed
#print axioms dictionaryTest_exact
#print axioms dictionaryTest_least
#print axioms dictionaryTest_native
#print axioms dictionaryTest_pr
end PropSnd.NumeralRule.SlotDirectCutoff
