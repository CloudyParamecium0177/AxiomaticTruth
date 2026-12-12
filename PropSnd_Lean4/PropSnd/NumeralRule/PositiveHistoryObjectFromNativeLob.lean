import PropSnd.NumeralRule.PositiveHistoryObjectFromD2
import PropSnd.NumeralRule.PositiveHistoryD2Induction
import PropSnd.NumeralRule.PositiveHistoryD2OpenStep

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic

/-- D2 for the literal vector checker in actual PA proof codes throughout
each model's ranks. This is proof existence, not a primitive recursive
function outputting codes. -/
theorem literal_vector_d2_all
    {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (i K : V) : LiteralVectorD2 i K := by
  intro p q hp hq
  exact native_encodedD2_all_of_rankAnd_step i K p q hp hq
    (fun j => native_open_rankAnd_step j K)

/-- Semantic preservation in every source model, including bounded truth
induction in addition to compositionality and regularity. -/
theorem rhoBox_preserves_CT0REG
    {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0) (reg : Simul.Reg U) (test : Program) :
    let S := fun s => U ((rhoActual test descentMajorant).eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S := by
  apply rhoBox_CT0REG_of_source_lob ct reg test
  intro p z a _ _ _ _ _ _ _
  exact initialLob_of_literal_d2 ct p z a (literal_vector_d2_all _ _)

/-- With the cutoff test arithmetical, the concrete box implementation
always satisfies compositionality and REG. No source Löb or coverage
assumptions remain in this direction. -/
theorem rhoBox_proves_compositional (test : Program) :
    rigidityTheory ⊢ compositionalPreimage (rhoActual test descentMajorant) :=
  rhoBox_proves_compositional_of_literal_d2 test (fun _ _ _ i K => literal_vector_d2_all i K)

/-- The remaining source input is an actual countable CT0 model with a
realized least nonstandard cutoff and its signed arithmetic prefix. -/
theorem rhoBox_not_proves_rigidity_of_cutoff_source
    {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] [Countable V]
    {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0) (test : Program)
    (p z : V) (hp : Nonstandard p) (hit : test.eval p = 1) (first : ∀ j < p, test.eval j ≠ 1)
    (chosen : CanonicalSignTable p z ∧ T (signedPrefix p z)) :
    ¬ rigidityTheory ⊢ rigiditySentence (rhoActual test descentMajorant) :=
  rhoBox_not_proves_rigidity_of_literal_d2 ct test p z hp hit first chosen literal_vector_d2_all

#print axioms literal_vector_d2_all
#print axioms rhoBox_preserves_CT0REG
#print axioms rhoBox_proves_compositional
#print axioms rhoBox_not_proves_rigidity_of_cutoff_source

end PropSnd.NumeralRule.PositiveHistory
