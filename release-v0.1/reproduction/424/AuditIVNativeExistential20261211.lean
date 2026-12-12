import PropSnd.NumeralRule.NativeExistentialToggle
import PropSnd.NumeralRule.NativeExistentialDual
import PropSnd.NumeralRule.NativeExistentialClauses
import PropSnd.NumeralRule.NativeExistentialObject
import PropSnd.NumeralRule.NativeExistentialPA
import PropSnd.NumeralRule.NativeExistentialBridge
import PropSnd.NumeralRule.NativeExistentialConjugate
import PropSnd.NumeralRule.NativeExistentialMain

#print axioms PropSnd.NumeralRule.NativeExistential.dual_twice
#print axioms PropSnd.NumeralRule.NativeExistential.dual_simul
#print axioms PropSnd.NumeralRule.NativeExistential.universal_to_existential
#print axioms PropSnd.NumeralRule.NativeExistential.existential_to_universal
#print axioms PropSnd.NumeralRule.NativeExistential.models_theory
#print axioms PropSnd.NumeralRule.NativeExistential.pa_dual_twice
#print axioms PropSnd.NumeralRule.NativeExistential.pa_dual_replace
#print axioms PropSnd.NumeralRule.NativeExistential.pa_dual_simul
#print axioms PropSnd.NumeralRule.NativeExistential.models_iff_pull
#print axioms PropSnd.NumeralRule.NativeExistential.pa_rho_sent
#print axioms PropSnd.NumeralRule.NativeExistential.pa_rho_idempotent
#print axioms PropSnd.NumeralRule.NativeExistential.preserves
#print axioms PropSnd.NumeralRule.NativeExistential.proves_compositional
#print axioms PropSnd.NumeralRule.NativeExistential.interprets
#print axioms PropSnd.NumeralRule.NativeExistential.countable_switch
#print axioms PropSnd.NumeralRule.NativeExistential.not_rigid
#print axioms PropSnd.NumeralRule.NativeExistential.idempotent_counterexample

open Lean Elab Command
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let modules : List Name := [`PropSnd.NumeralRule.NativeExistentialToggle, `PropSnd.NumeralRule.NativeExistentialDual, `PropSnd.NumeralRule.NativeExistentialClauses, `PropSnd.NumeralRule.NativeExistentialObject, `PropSnd.NumeralRule.NativeExistentialPA, `PropSnd.NumeralRule.NativeExistentialBridge, `PropSnd.NumeralRule.NativeExistentialConjugate, `PropSnd.NumeralRule.NativeExistentialMain]
  let mut observed : NameSet := {}
  let mut count : Nat := 0
  let mut st : CollectAxioms.State := {}
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some m := env.header.moduleNames[idx.toNat]? then
        if modules.contains m then
          count := count + 1
          observed := observed.insert m
          st := (((CollectAxioms.collect name).run env).run st).2
  for m in modules do
    unless observed.contains m do throwError "No declarations found in {m}"
  let extra := st.axioms.filter (fun a => !allowed.contains a)
  logInfo m!"Primitive existential form: audited {count} declarations in {modules.length} modules, including private helpers. Transitive axioms: {st.axioms.qsort (·.toString < ·.toString)}"
  unless extra.isEmpty do throwError "unexpected axioms {extra}"
