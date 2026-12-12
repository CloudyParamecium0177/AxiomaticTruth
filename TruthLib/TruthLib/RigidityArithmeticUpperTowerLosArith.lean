import TruthLib.RigidityArithmeticUpperTowerLos

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

namespace Compact
open Filter
local notation "𝒰" => hyperfilter ℕ
variable {P : Panel} {i : ℕ}

@[simp] theorem coords_nil (k : ℕ) : coords (![] : Fin 0 → Domain P i) k = ![] := by
  apply Matrix.empty_eq

theorem sample_semisentence (n p : Domain P i) :
    (ℒₒᵣ).IsSemisentence n p ↔ ∀ᶠ k in 𝒰, (ℒₒᵣ).IsSemisentence (sample n k) (sample p k) := by
  simpa [FirstOrder.Semiformula.Evalb] using los (isSemisentence ℒₒᵣ).val ![n,p]

theorem sample_semiformula (n p : Domain P i) :
    IsSemiformula ℒₒᵣ n p ↔ ∀ᶠ k in 𝒰, IsSemiformula ℒₒᵣ (sample n k) (sample p k) := by
  simpa [FirstOrder.Semiformula.Evalb] using los (isSemiformula ℒₒᵣ).val ![n,p]

theorem sample_sigma (a n p : Domain P i) :
    SigmaPullback a n p ↔ ∀ᶠ k in 𝒰, SigmaPullback (sample a k) (sample n k) (sample p k) := by
  simpa [FirstOrder.Semiformula.Evalb,sigmaPullbackGraph_iff] using los sigmaPullbackGraph.val ![a,n,p]

theorem sample_isBounded (p : Domain P i) :
    IsBounded p ↔ ∀ᶠ k in 𝒰, IsBounded (sample p k) := by
  simpa [FirstOrder.Semiformula.Evalb] using los isBounded.val ![p]

theorem sample_boundedSat (e p : Domain P i) :
    BoundedSatisfied e p ↔ ∀ᶠ k in 𝒰, BoundedSatisfied (sample e k) (sample p k) := by
  simpa [FirstOrder.Semiformula.Evalb] using los boundedSatisfied.val ![e,p]

theorem sample_bit (x y : Domain P i) :
    x ∈ y ↔ ∀ᶠ k in 𝒰, (sample x k) ∈ (sample y k) := by
  simpa [FirstOrder.Semiformula.Evalb] using los bitDef.val ![x,y]

theorem sample_len (e : Domain P i) :
    ∀ᶠ k in 𝒰, sample (len e) k = (len (sample e k)) := by
  have h := (los lenDef.val ![len e,e]).mp (by simp)
  simpa [FirstOrder.Semiformula.Evalb] using h

theorem sample_adjoin (x e : Domain P i) :
    ∀ᶠ k in 𝒰, sample (x ∷ e) k = ((sample x k) ∷ (sample e k)) := by
  have h := (los adjoinDef.val ![x ∷ e,x,e]).mp (by simp)
  simpa [FirstOrder.Semiformula.Evalb] using h

theorem sample_neg (p : Domain P i) :
    ∀ᶠ k in 𝒰, sample (neg ℒₒᵣ p) k = (neg ℒₒᵣ (sample p k)) := by
  have h := (los (negGraph ℒₒᵣ).val ![neg ℒₒᵣ p,p]).mp (by simp)
  simpa [FirstOrder.Semiformula.Evalb] using h

theorem sample_or (p q : Domain P i) :
    ∀ᶠ k in 𝒰, sample (p ^⋎ q) k = ((sample p k) ^⋎ (sample q k)) := by
  have h := (los qqOrDef.val ![p ^⋎ q,p,q]).mp (by simp)
  simpa [FirstOrder.Semiformula.Evalb] using h

theorem sample_and (p q : Domain P i) :
    ∀ᶠ k in 𝒰, sample (p ^⋏ q) k = ((sample p k) ^⋏ (sample q k)) := by
  have h := (los qqAndDef.val ![p ^⋏ q,p,q]).mp (by simp)
  simpa [FirstOrder.Semiformula.Evalb] using h

theorem sample_ex (p : Domain P i) :
    ∀ᶠ k in 𝒰, sample (^∃ p) k = (^∃ (sample p k)) := by
  have h := (los qqExsDef.val ![^∃ p,p]).mp (by simp)
  simpa [FirstOrder.Semiformula.Evalb] using h

theorem sample_all (p : Domain P i) :
    ∀ᶠ k in 𝒰, sample (^∀ p) k = (^∀ (sample p k)) := by
  have h := (los qqAllDef.val ![^∀ p,p]).mp (by simp)
  simpa [FirstOrder.Semiformula.Evalb] using h

theorem sample_subst (e p : Domain P i) :
    ∀ᶠ k in 𝒰, sample (subst ℒₒᵣ e p) k = (subst ℒₒᵣ (sample e k) (sample p k)) := by
  have h := (los (substsGraph ℒₒᵣ).val ![subst ℒₒᵣ e p,e,p]).mp (by simp)
  simpa [FirstOrder.Semiformula.Evalb] using h

theorem sample_values (a n e : Domain P i) :
    ∀ᶠ k in 𝒰, sample (termValVec a n e) k = (termValVec (sample a k) (sample n k) (sample e k)) := by
  have h := (los termValVecGraph.val ![termValVec a n e,a,n,e]).mp (by simp)
  simpa [FirstOrder.Semiformula.Evalb] using h


theorem sample_bool (d : Bool) (p q : Domain P i) :
    ∀ᶠ k in 𝒰, sample (boolCode d p q) k = boolCode d (sample p k) (sample q k) := by
  cases d
  · exact sample_or p q
  · exact sample_and p q

end Compact

end TruthLib.RigidityArithmeticUpper.Tower
