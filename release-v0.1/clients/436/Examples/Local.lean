import TruthLib.EASyntax.Local

namespace TruthLib.PublicExamples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EASyntax EAPaperNumeralSatisfaction EATypedPrefix
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem both_closures :
    LocallyDelta0 (fun v : Fin 5 → V =>
      (ParsedPacket (v 0) (v 1) (v 2) ∧ v 4 = denseClose (v 0) (v 3)) ∧
      (ParsedPacket (v 0) (v 1) (v 2) ∧ v 4 = EAPaperTruthRead.close (v 0) (v 3))) :=
  denseClose_graph_local.and nameClose_graph_local

#print axioms both_closures
end TruthLib.PublicExamples
