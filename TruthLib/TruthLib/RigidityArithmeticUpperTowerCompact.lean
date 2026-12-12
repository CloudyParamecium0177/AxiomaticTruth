import TruthLib.RigidityArithmeticUpperTowerLosEnd
import TruthLib.RigidityArithmeticUpperTowerLosQuant

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

namespace Compact
open Filter
local notation "𝒰" => hyperfilter ℕ
variable (P : Panel)

theorem rise_mono (i : ℕ) : rise (limitCut P i) ≤ limitCut P (i+1) := by
  apply (sample_le _ _).mpr
  filter_upwards [sample_rise (limitCut P i),sample_cut P i,sample_cut P (i+1)] with k hr hc hc'
  rw [hr,hc,hc']
  exact ((P k).edge i).mono

theorem rise_agrees (i : ℕ) (p e : Domain P i) (h : Ready (limitCut P i) (len e) p) :
    reader (rise p) (rise e) ↔ reader p e := by
  apply event_iff
  filter_upwards [sample_ready h,sample_rise p,sample_rise e] with k hp hr hs
  rw [hr,hs]
  exact ((P k).edge i).agrees _ _ hp

noncomputable def edge (i : ℕ) : Edge (node P i) (node P (i+1)) :=
  ⟨riseEnd P i,rise_elementary P i,rise_mono P i,rise_agrees P i⟩

noncomputable def ladder : Ladder where
  node := node P
  edge := edge P

instance small (i : ℕ) : Countable ((ladder P).node i).carrier := domain_small P i

/-- Each pair of edges has genuine two-step coverage on every
sufficiently long finite panel. All these countably many conclusions
hold together on a single small quotient tower. -/
theorem covers (h : ∀ n i, i < n → (P n).Covers i) (i : ℕ) :
    (ladder P).Covers i := by
  intro x
  change rise (rise (P:=P) (i:=i) x) ≤ limitCut P (i+2)
  apply (sample_le _ _).mpr
  have hlarge : ∀ᶠ k in 𝒰, i < k := (eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [sample_rise (rise (P:=P) (i:=i) x),sample_rise (P:=P) (i:=i) x,
    sample_cut P (i+2),hlarge] with k h2 h1 hc hk
  rw [h2,h1,hc]
  exact h k i hk _

theorem preserves (φ : ArithmeticSentence)
    (hφ : ∀ k, ((P k).node 0).carrier↓[ℒₒᵣ] ⊧ φ) :
    (ladder P).thin.Limit↓[ℒₒᵣ] ⊧ φ := by
  apply ((ladder P).preserves_arithmetic φ).mpr
  exact (los_sentence P 0 φ).mpr (Eventually.of_forall hφ)

theorem preserves_theory (T : ArithmeticTheory)
    (hT : ∀ k, ((P k).node 0).carrier↓[ℒₒᵣ] ⊧* T) :
    (ladder P).thin.Limit↓[ℒₒᵣ] ⊧* T :=
  ⟨fun φ hφ => preserves P φ (fun k => (models_theory_iff.mp (hT k)) φ hφ)⟩

theorem compact_tower (T : ArithmeticTheory)
    (finite : ∀ n : ℕ, ∃ L : Ladder, (L.node 0).carrier↓[ℒₒᵣ] ⊧* T ∧ ∀ i < n, L.Covers i) :
    ∃ (C : Stages) (F : Fragments C),
      C.Limit↓[ℒₒᵣ] ⊧* T ∧ ∀ i, ClosesTerms (F.S i) := by
  choose R ht h using finite
  exact ⟨(ladder R).thin,(ladder R).fragments (covers R h),preserves_theory R T ht,
    (ladder R).terms (covers R h)⟩

end Compact

end TruthLib.RigidityArithmeticUpper.Tower
