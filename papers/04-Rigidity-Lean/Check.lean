import RigidityConsequences
import Lean.Util.CollectAxioms

open Lean Elab Command
open RigidityConsequences

#check @corollary_six
#print arithmeticAdd
#print Results
#check @Results.extensions
#check @Results.positive
#check @Results.negative
#check @Results.internal
#print axioms corollary_six

set_option maxHeartbeats 0 in
run_cmd do
  let deps ← collectAxioms ``RigidityConsequences.corollary_six
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := deps.filter fun n => !(allowed.contains n)
  unless unexpected.isEmpty do throwError "Unexpected axioms {unexpected}"
  IO.println "The axiom check passed."
