import TruthLib.EATruth.Raw
import TruthLib.EACanonicalDenseRead

/-! The two concrete theories, on one arithmetic reduct. -/
namespace TruthLib.EAPaperTheorem4
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic EACanonicalDenseRead
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Exact domain typing and all of the canonical binary satisfaction
clauses; storing them separately preserves the direct clause API. -/
structure TypedCanonicalCS (D : V → V → Prop) : Prop where
  typed : ∀ s a, D s a → EAPaperInstanceGraphClosing.Legal s a (EACanonicalDenseRead.root s)
  clauses : CanonicalCS D

end TruthLib.EAPaperTheorem4

namespace TruthLib.EATruth
export EAPaperTheorem4 (TypedCanonicalCS)
export EAPaperRawCT (RawCT)
end TruthLib.EATruth
