import PropSnd.NumeralRule.PositiveHistoryBadRankStart
import PropSnd.NumeralRule.PositiveHistoryBoxMajorant

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Input box begins with p, z, i. The fixed output is the literal existential
request over the actual vector prefix and literal bottom. -/
noncomputable def badStartBoxP : Program :=
  let p := Program.fst .arg
  let z := Program.fst (.snd .arg)
  let i := Program.fst (.snd (.snd .arg))
  let D := Program.call vectorPrefixTheoryP (.pair p z)
  let bot := Program.neg (.eqn .zero .zero)
  Program.exQ .one (.call badStartP (.pair D (.pair i bot)))

theorem badStartBoxP_exact (p z i x y u : V) :
    badStartBoxP.eval (boxInput p z i x y u) =
      exQ 1 (badStart (vectorPrefixTheory p z) i (Code.neg (Code.eqn 0 0))) := by
  simp [badStartBoxP,boxInput,Program.exQ,Program.neg,Program.allQ,Program.eqn,Program.tag,
    Code.exQ,Code.neg,Code.allQ,Code.eqn,badStartP_exact,vectorPrefixTheory]

theorem badStartBoxP_dominated (ps : List Program) (hmem : badStartBoxP ∈ ps)
    (p z i b g : V) (hp : p≤max b g) (hz : z≤max b g) (hi : i≤max b g) :
    exQ 1 (badStart (vectorPrefixTheory p z) i (Code.neg (Code.eqn 0 0))) ≤
      (boxedMajorantP ps).eval ⟪b,g⟫ := by
  rw [← badStartBoxP_exact p z i 0 0 0]
  exact boxedMajorant_bounds ps hmem b g p z i 0 0 0 hp hz hi (zero_le _) (zero_le _) (zero_le _)

#print axioms badStartBoxP_exact
#print axioms badStartBoxP_dominated

end PropSnd.NumeralRule.PositiveHistory
