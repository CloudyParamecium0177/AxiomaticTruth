import PropSnd.NumeralRule.PositiveHistoryObjectFromNativeLob
import PropSnd.NumeralRule.PositiveHistoryCutoffSource

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

/-- Single-test assembly. Both hypotheses refer to exactly the program
used by the explicit transformation. This does not yet verify either
hypothesis for the manuscript's executable A_ω contradiction checker. -/
theorem rhoBox_not_proves_rigidity_of_test (test : Program)
    (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1)
    (hn : ¬ rigidityTheory ⊢ cutoffNoHit test) :
    ¬ rigidityTheory ⊢ rigiditySentence (rhoActual test descentMajorant) := by
  obtain ⟨V,arith,pa,count,T,ct,_,p,z,hp,hit,first,canon,pref⟩ :=
    countable_cutoff_source test std hn
  letI : ORingStructure V := arith
  letI : V ⊧ₘ* 𝗣𝗔 := pa
  letI : Countable V := count
  exact rhoBox_not_proves_rigidity_of_cutoff_source ct test p z hp hit first ⟨canon,pref⟩

theorem rhoBox_fixed_standard_of_nat_no_hit
    {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (test : Program)
    (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1) (s : ℕ) :
    (rhoActual test descentMajorant).eval (s : V) = (s : V) := by
  apply rhoActual_fixed_standard
  intro j
  rw [program_eval_nat_cast]
  exact_mod_cast (std j)

theorem rhoBox_counterexample_of_single_test (test : Program)
    (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1)
    (hn : ¬ rigidityTheory ⊢ cutoffNoHit test) :
    ∃ (V : Type) (_ : ORingStructure V) (_ : V ⊧ₘ* 𝗣𝗔) (_ : Countable V) (U : V → Prop),
      (expanded U).toStruc ⊧* CT0 ∧ Simul.Reg U ∧
      let S := fun s => U ((rhoActual test descentMajorant).eval s)
      (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S ∧
        ∃ e : V, Code.Sent e ∧ U e ∧ ¬ S e := by
  apply countable_box_countermodel_of_test test std hn
  intro V _ _ T ct p z a _
  exact initialLob_of_literal_d2 ct p z a (literal_vector_d2_all _ _)

#print axioms rhoBox_not_proves_rigidity_of_test
#print axioms rhoBox_fixed_standard_of_nat_no_hit
#print axioms rhoBox_counterexample_of_single_test

end PropSnd.NumeralRule.PositiveHistory
