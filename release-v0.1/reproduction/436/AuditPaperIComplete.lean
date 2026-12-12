import TruthLib.PaperINonprime
import TruthLib.PaperIConversionTyping
import Lean.Util.CollectAxioms

open TruthLib.DefinableElements TruthLib.Nonprime
#check @exists_nonprime_with_cofinal_definables
#check @exists_nonprime_model_allDEF_defineUTB
#check @cofinal_defines_UTB
#check @toUnary_typed
#check @legal_sentence_iff_has_presentation
#check @fromUnary_USB
#print axioms exists_nonprime_model_allDEF_defineUTB
#print axioms toUnary_typed
#print axioms fromUnary_USB

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let wanted : Array Name :=
    #[`TruthLib.DefinableElements, `TruthLib.DefinableElementsCore, `TruthLib.NonprimeExtension,
      `TruthLib.NonprimeSeedSource, `TruthLib.NonprimeSkolem,
      `TruthLib.NonprimeCofinalHull, `TruthLib.NonprimeHullTransfer,
      `TruthLib.DefinableImage, `TruthLib.NonprimeHullProfile,
      `TruthLib.NonprimeCriterion, `TruthLib.NonprimeCofinalExample,
      `TruthLib.PaperINonprime, `TruthLib.ModernClosedTyping,
      `TruthLib.PaperIConversionTyping]
  let mut seen : Array Name := #[]
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some mod := env.header.moduleNames[idx.toNat]? then
        if wanted.contains mod then
          names := names.push name
          unless seen.contains mod do seen := seen.push mod
  let missing := wanted.filter (fun m => !seen.contains m)
  unless missing.isEmpty do throwError "Unaudited Paper I modules: {missing}"
  let mut deps : Array Name := #[]
  for n in names do
    for ax in (← collectAxioms n) do
      unless deps.contains ax do deps := deps.push ax
  let sorted := deps.qsort Name.lt
  let extra := sorted.filter (fun a => !([ ``propext, ``Classical.choice, ``Quot.sound ] : List Name).contains a)
  logInfo m!"Audited {names.size} declarations in {seen.size} Paper I modules, with transitive axioms {sorted}"
  unless extra.isEmpty do throwError "Unexpected axioms: {extra}"
