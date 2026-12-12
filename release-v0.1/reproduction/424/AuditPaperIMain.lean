import PropSnd.Definability.CanonicalUTBClassification
import PropSnd.Definability.CanonicalTruth
import PropSnd.Definability.CanonicalUnary
import PropSnd.Definability.StandardMinimum
import PropSnd.Definability.Cofinal

/-! Staged audit covering every declaration written in the imported
Definability modules, including private auxiliaries. This is not a full
repository audit, and intentionally does not import unfinished modules. -/

open Lean Elab Command

elab "#audit_definability_stage" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut st : CollectAxioms.State := {}
  let mut names : Array Name := #[]
  let mut modules : Array Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := (env.header.moduleNames[idx.toNat]?).getD .anonymous
      if (`PropSnd.Definability).isPrefixOf m then
        names := names.push name
        unless modules.contains m do modules := modules.push m
        st := (((CollectAxioms.collect name).run env).run st).2
  unless modules.contains `PropSnd.Definability.CanonicalTruth &&
      modules.contains `PropSnd.Definability.CanonicalUnary &&
      modules.contains `PropSnd.Definability.StandardMinimum &&
      modules.contains `PropSnd.Definability.Cofinal &&
      modules.contains `PropSnd.Definability.CanonicalInstanceAgreement &&
      modules.contains `PropSnd.Definability.CanonicalUTBClassification do
    throwError "a requested stage module was not covered"
  let extra := st.axioms.filter (fun a => !allowed.contains a)
  logInfo m!"checked {names.size} declarations in {modules.qsort (·.toString < ·.toString)}; transitive axioms {st.axioms.qsort (·.toString < ·.toString)}"
  unless extra.isEmpty do
    for n in names do
      let axs ← collectAxioms n
      let e := axs.filter (fun a => !allowed.contains a)
      unless e.isEmpty do logInfo m!"FLAGGED {n} uses {e}"
    throwError "unexpected axioms: {extra}"

#audit_definability_stage

open PropSnd.Definability
#print IsDEF
#print standardCode
#print CanonicalUTB
#check @canonicalInstance_arityZero
#check @pa_instanceTotal
#check @existsDEF_noUTB
#check @cofinal_of_allDEF_defineUTB
#check @canonicalUnaryFormula_spec
#check @canonicalUnary_standardCode
#check @canonicalUnary_decodeNat
#check @standard_minimum_of_standard_witness

#check @Cofinal.cofinal_defines_USB
#check @Cofinal.allDEF_defineUSB_iff_cofinal

#check @canonicalInstance_agreement
#check @cofinal_defines_canonicalUTB
#check @allDEF_defineUTB_iff_cofinal
#print axioms cofinal_defines_canonicalUTB
#print axioms allDEF_defineUTB_iff_cofinal
