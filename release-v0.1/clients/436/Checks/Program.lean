import TruthLib.Checker.ReplacePA

/-!
The numbers below exercise the label test, not a PA derivation. In the
pairing convention used by the program, the input 8101 has sequent 0,
rule tag 9 and label 0. With q = 2, changing g from 0 to 1 switches
from a weakening node to the unchanged input. No proof is claimed for q.
-/

namespace Consumer.Program
open TruthLib.Checker
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

#eval (Replace.translate 0 2 8101, Replace.translate 1 2 8101)

/-- The computational and arithmetic readings agree for every supplied
standard triple. This includes malformed inputs. -/
theorem supplied_parameters {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (g q d : ℕ) :
    V ⊧/![(Replace.translate g q d : V),(g : V),(q : V),(d : V)] Replace.graph.val :=
  (Replace.graph_translate g q d _).mpr rfl

/-- The closed unary specializations are PR mathematically. Their
noncomputable proof choices are not being evaluated above. -/
theorem fixed_specializations :
    Primrec (Legacy.toModern : ℕ → ℕ) ∧ Primrec (Legacy.toLegacy : ℕ → ℕ) :=
  ⟨Legacy.toModern_primrec, Legacy.toLegacy_primrec⟩

#print axioms supplied_parameters
#print axioms fixed_specializations
#print axioms TruthLib.Checker.Replace.translate_primrec_joint
#print axioms TruthLib.Checker.Legacy.toModernSeed_checked
#print axioms TruthLib.Checker.Legacy.toLegacySeed_checked
end Consumer.Program
