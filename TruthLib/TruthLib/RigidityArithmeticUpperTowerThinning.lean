import TruthLib.RigidityArithmeticUpperTowerNodes

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

/-- A tower is allowed to be stationary after a specified finite
number of applications of the successor construction. -/
structure Ladder where
  node : ℕ → Node
  edge : ∀ i, Edge (node i) (node (i+1))

namespace Ladder
variable (L : Ladder)

/-- In a finite construction, only this property is lost when
the remaining stages are filled out by identities. -/
def Covers (i : ℕ) : Prop :=
  ∀ x, ((L.edge i).trans (L.edge (i+1))).map x ≤ (L.node (i+2)).cut

/-- A proper extension supplies a target bound above every preceding
element. The next extension then inherits that very bound. -/
theorem covers_of_fresh (i : ℕ) (fresh : (L.node (i+1)).carrier)
    (large : ∀ x, (L.edge i).map x < fresh)
    (inherit : (L.edge (i+1)).map fresh = (L.node (i+2)).cut) :
    L.Covers i :=
  (L.edge i).trans_above (L.edge (i+1)) fresh large inherit

def even : ℕ → ℕ
  | 0 => 0
  | i+1 => even i + 2

variable [small : ∀ i, Countable (L.node i).carrier]

noncomputable def thin : Stages where
  dom i := (L.node (even i)).carrier
  small i := small (even i)
  step i := ((L.edge (even i)).trans (L.edge (even i+1))).map
  elem i := ((L.edge (even i)).trans (L.edge (even i+1))).elem

noncomputable def fragments (h : ∀ i, L.Covers i) : Fragments L.thin where
  cutoff i := (L.node (even i)).cut
  S i := (L.node (even i)).sat
  above i := h (even i)
  agrees i := ((L.edge (even i)).trans (L.edge (even i+1))).agrees
  boolean i := (L.node (even i)).laws.boolean
  negate i := (L.node (even i)).laws.negate
  exists_ i := (L.node (even i)).laws.exists_
  forall_ i := (L.node (even i)).laws.forall_
  bounded i := (L.node (even i)).laws.bounded
  coded i := (L.node (even i)).laws.coded

theorem terms (h : ∀ i, L.Covers i) : ∀ i, ClosesTerms ((L.fragments h).S i) :=
  fun i => (L.node (even i)).laws.terms

theorem preserves_arithmetic (φ : ArithmeticSentence) :
    (L.thin.Limit)↓[ℒₒᵣ] ⊧ φ ↔ (L.node 0).carrier↓[ℒₒᵣ] ⊧ φ :=
  IsElementary.models_iff (L.thin.stageEnd_elementary 0) φ

end Ladder

end TruthLib.RigidityArithmeticUpper.Tower
