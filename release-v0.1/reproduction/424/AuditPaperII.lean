import PropSnd.PaperII
/-! Unified Paper II audit. Checks all declarations from transitive imported
PropSnd modules, including private helpers, not just the public endpoints. -/
open Lean Elab Command

/-- Axiom closure of every declaration defined in a module under the given prefix, in
one shared traversal (see the module docstring). -/
elab "#audit_axioms_shared_modules " ns:ident : command => do
  let env ← getEnv
  let pre := ns.getId
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut st : CollectAxioms.State := {}
  let mut names : Array Name := #[]
  let mut outside := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := (env.header.moduleNames[idx.toNat]?).getD .anonymous
      if pre.isPrefixOf m then
        names := names.push name
        unless pre.isPrefixOf ((privateToUserName? name).getD name) do outside := outside + 1
        st := (((CollectAxioms.collect name).run env).run st).2
  let extra := st.axioms.filter (fun a => !std.contains a)
  logInfo m!"modules under {pre}: checked {names.size} constants ({outside} of them outside the {pre} namespace); constants visited in the shared traversal: {st.visited.size}; union of axioms used: {st.axioms.qsort (·.toString < ·.toString)}; other axioms: {extra}"
  unless extra.isEmpty do
    for n in names do
      let axs ← collectAxioms n
      let e := axs.filter (fun a => !std.contains a)
      unless e.isEmpty do logInfo m!"  FLAGGED {n} uses {e}"
    throwError "axioms other than propext, Classical.choice, Quot.sound are used"

#audit_axioms_shared_modules PropSnd

#check PropSnd.Reflection.OldKernel.PA_global_reflection_old_codes
#print axioms PropSnd.Reflection.OldKernel.PA_global_reflection_old_codes
#check PropSnd.Reflection.OldKernel.CT0_proves_PA_global_reflection
#print axioms PropSnd.Reflection.OldKernel.CT0_proves_PA_global_reflection
#check PropSnd.Reflection.OldKernel.CSnd_proves_PA_consistency
#print axioms PropSnd.Reflection.OldKernel.CSnd_proves_PA_consistency
#check PropSnd.Reflection.OldKernel.CSnd_not_arithmetically_conservative
#print axioms PropSnd.Reflection.OldKernel.CSnd_not_arithmetically_conservative
#check PropSnd.Reflection.OldKernel.CSndNV_proves_PA_consistency
#print axioms PropSnd.Reflection.OldKernel.CSndNV_proves_PA_consistency
#check PropSnd.Hilbert.Object.CSnd_equiv_CInd
#print axioms PropSnd.Hilbert.Object.CSnd_equiv_CInd
#check PropSnd.Hilbert.Object.CTSnd_equiv_CT0
#print axioms PropSnd.Hilbert.Object.CTSnd_equiv_CT0
#check PropSnd.Hilbert.Object.CSndNV_equiv_CIndNV
#print axioms PropSnd.Hilbert.Object.CSndNV_equiv_CIndNV
#check PropSnd.Hilbert.Object.CTSndNV_equiv_CT0NV
#print axioms PropSnd.Hilbert.Object.CTSndNV_equiv_CT0NV
#check PropSnd.Hilbert.Generator.numeralProofGenerator
#print axioms PropSnd.Hilbert.Generator.numeralProofGenerator
#check PropSnd.Hilbert.Rosser.pa_equivalence
#print axioms PropSnd.Hilbert.Rosser.pa_equivalence
#check PropSnd.Hilbert.Rosser.pa_completeness
#print axioms PropSnd.Hilbert.Rosser.pa_completeness
#check PropSnd.Witness.ContextSelector.context_original_assignment_equivalence
#print axioms PropSnd.Witness.ContextSelector.context_original_assignment_equivalence
#check PropSnd.Witness.ContextIteration.horner_assignment_equivalence
#print axioms PropSnd.Witness.ContextIteration.horner_assignment_equivalence
#check PropSnd.Hilbert.Object.theorem_4_1
#check PropSnd.Hilbert.Object.theorem_4_1_nv
#check PropSnd.Hilbert.Progression.CTtermPSProg_equiv_CT0term
#check PropSnd.Hilbert.IteratedSelector.CTtermPSPower_equiv_CT0term
#check PropSnd.Witness.witness_classes
#check PropSnd.Witness.EraseVacuous.arithmeticTransferTerm
#check PropSnd.Witness.EraseVacuous.Countermodel.counterexample
