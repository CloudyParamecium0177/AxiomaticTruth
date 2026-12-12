import PropSnd.NumeralRule.NativeTraceDual
import PropSnd.NumeralRule.NativeTraceDualModels
import PropSnd.NumeralRule.NativeTraceDualWitness
import PropSnd.NumeralRule.NativeTraceDualMain
#print axioms PropSnd.NumeralRule.NativeTrace.conjugate_eval
#print axioms PropSnd.NumeralRule.NativeTrace.conjugate_standard
#print axioms PropSnd.NumeralRule.NativeTrace.conjugate_off
#print axioms PropSnd.NumeralRule.NativeTrace.conjugate_sent
#print axioms PropSnd.NumeralRule.NativeTrace.conjugate_idempotent
#print axioms PropSnd.NumeralRule.NativeTrace.pa_sent_of
#print axioms PropSnd.NumeralRule.NativeTrace.pa_off_of
#print axioms PropSnd.NumeralRule.NativeTrace.pa_idem_of
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_eval
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_std
#print axioms PropSnd.NumeralRule.NativeTrace.run_of_standard
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_run
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_off
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_sent
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_idem
#print axioms PropSnd.NumeralRule.NativeTrace.pa_chosenDual_sent
#print axioms PropSnd.NumeralRule.NativeTrace.pa_chosenDual_off
#print axioms PropSnd.NumeralRule.NativeTrace.pa_chosenDual_idem
#print axioms PropSnd.NumeralRule.NativeTrace.untyped_slot
#print axioms PropSnd.NumeralRule.NativeTrace.chosenUniversal_preserves
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_preserves
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_compositional
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_interprets
#print axioms PropSnd.NumeralRule.NativeTrace.dual_marked_reversal
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_countable
#print axioms PropSnd.NumeralRule.NativeTrace.chosenDual_not_rigid
#print axioms PropSnd.NumeralRule.NativeTrace.chosen_idempotent_counterexample

open Lean Elab Command

/- Follow proof bodies as well as declaration types. The expanded-theory
proof is imported only for its reusable syntax and interpretation tools;
its marker, its diagonal and its countable witness must not be used. -/
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[`PropSnd.NumeralRule.NativeTrace.chosen_idempotent_counterexample]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | throwError m!"Missing declaration: {c}"
    let deps := ci.type.getUsedConstants ++
      ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    for d in deps do
      unless seen.contains d do stack := stack.push d
  for n in #[`ATPortableBounded.GroundTrace.Source,
      `PropSnd.NumeralRule.SlotDirectCutoff.chosenTest,
      `PropSnd.NumeralRule.SlotDirectCutoff.chosenRho,
      `PropSnd.NumeralRule.NativeTrace.chosenDual,
      `PropSnd.NumeralRule.NativeTrace.dual_marked_reversal,
      `PropSnd.NumeralRule.NativeRankSource.Reversal] do
    unless seen.contains n do throwError m!"Absent selected dependency: {n}"
    logInfo m!"Selected dependency: {n}"
  for n in #[`PropSnd.NumeralRule.NativeExpanded.G,
      `PropSnd.NumeralRule.NativeExpanded.marker,
      `PropSnd.NumeralRule.NativeExpanded.rho,
      `PropSnd.NumeralRule.NativeExpanded.rho_spec,
      `PropSnd.NumeralRule.NativeExistential.rho] do
    if seen.contains n then throwError m!"Unexpected alternative dependency: {n}"
    logInfo m!"Not in closure: {n}"
  logInfo m!"Dependencies of the selected primitive-existential result: {seen.size} constants."
