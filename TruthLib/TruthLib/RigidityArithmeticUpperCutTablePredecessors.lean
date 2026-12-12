import TruthLib.RigidityArithmeticUpperCutTableLeaf
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
open InternalPrefix.Merge.Normalize
open SigmaStarSeed

theorem oldCutPredecessors_bounded (b : M) :
    IsBounded (oldCutPredecessors b).val := by
  rw [oldCutPredecessors_prenex]
  have h := IsBounded.ball (Arithmetic.numeral_uterm b) (predecessorDisj_bounded b)
  rw [numeral_bShift] at h
  exact h

theorem oldCutPredecessors_scope (c b : M) :
    SigmaPullback c 0 (oldCutPredecessors b).val :=
  sigmaPullback_bounded (oldCutPredecessors_sentence b).1 (oldCutPredecessors_bounded b)

end TruthLib.RigidityArithmeticUpper.CutLanguage
