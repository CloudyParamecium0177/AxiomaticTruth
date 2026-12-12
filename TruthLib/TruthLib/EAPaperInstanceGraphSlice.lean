import TruthLib.EAPaperInstanceGraphAssignments
import TruthLib.EAFreeSlotReflection

/-! The canonical set of free names is unchanged by literal re-lexing of a parsed subtree. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAPaperInstanceGraphClosing
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem TokenEmbedding.freeNameMask_eq {s t d i : V} (h : TokenEmbedding s t d)
    (hi : i < EA.lh s) (hs : sort s i ≠ 0) :
    maskOf t (d+i) = maskOf s i := by
  exact EA.mem_ext (fun x => (maskOf_iff _ _ x).trans ((h.freeSlot_iff hi hs).trans (maskOf_iff _ _ x).symm))
end TruthLib.EATypedPrefix
