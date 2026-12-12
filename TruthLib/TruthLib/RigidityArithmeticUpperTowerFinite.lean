import TruthLib.RigidityArithmeticUpperTowerThinning

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

namespace Ladder

noncomputable def constant (A : Node) : Ladder where
  node _ := A
  edge _ := Edge.identity A

noncomputable def prepend {A : Node} (L : Ladder) (f : Edge A (L.node 0)) : Ladder where
  node
    | 0 => A
    | i+1 => L.node i
  edge
    | 0 => f
    | i+1 => L.edge i

/-- The first reader on the tail inherits a *preassigned* source
bound. The next bound is only chosen after forming this extension. -/
def FromBound (N : ℕ) (A : Node) (a : A.carrier) : Prop :=
  ∃ (L : Ladder) (f : Edge A (L.node 0)), f.map a = (L.node 0).cut ∧
    ∀ i < N, (L.prepend f).Covers i

def cost : ℕ → ℕ
  | 0 => 2
  | n+1 => cost n + 2

variable (Stage : ℕ → Node → Prop)
variable (step : ∀ (n : ℕ) (A : Node), Stage (n+2) A → ∀ a, A.cut ≤ a →
    ∃ (B : Node) (f : Edge A B) (fresh : B.carrier), Stage n B ∧
      f.map a = B.cut ∧ ∀ x, f.map x < fresh)

include step in
theorem finite_from_bound (N : ℕ) (A : Node) (h : Stage (cost N) A)
    (a : A.carrier) (ha : A.cut ≤ a) : FromBound N A a := by
  induction N generalizing A with
  | zero =>
    obtain ⟨B,f,_,_,hf,_⟩ := step 0 A h a ha
    exact ⟨constant B,f,hf,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨B,f,x,hB,hf,hx⟩ := step (cost n) A h a ha
    have hb : B.cut ≤ x := hf ▸ (hx a).le
    obtain ⟨L,g,hg,hcov⟩ := ih B hB x hb
    refine ⟨L.prepend g,f,hf,?_⟩
    intro i hi
    cases i with
    | zero => exact f.trans_above g x hx hg
    | succ i => exact hcov i (Nat.lt_of_succ_lt_succ hi)

include step in
/-- Arbitrarily long *standard finite* arrays. The final identity
padding does not imply coverage at any index after the specified one. -/
theorem finite_panel (Q : Node → Prop) (seed : ∀ n, ∃ A, Stage n A ∧ Q A) :
    ∃ P : ℕ → Ladder, (∀ n, Q ((P n).node 0)) ∧
      ∀ n i, i < n → (P n).Covers i := by
  have h (n : ℕ) : ∃ L : Ladder, Q (L.node 0) ∧ ∀ i < n, L.Covers i := by
    obtain ⟨A,ha,hq⟩ := seed (cost n)
    obtain ⟨L,f,_,hc⟩ := finite_from_bound Stage step n A ha A.cut le_rfl
    exact ⟨L.prepend f,hq,hc⟩
  choose P hq hc using h
  exact ⟨P,hq,hc⟩

end Ladder

end TruthLib.RigidityArithmeticUpper.Tower
