import TruthLib.RigidityArithmeticUpperTowerLosArith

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

noncomputable def limitCut (P : Panel) (i : ℕ) : Domain P i := applyOp .cutoff ![]

theorem sample_cut (P : Panel) (i : ℕ) :
    ∀ᶠ k in 𝒰, sample (limitCut P i) k = ((P k).node i).cut :=
  sample_op .cutoff (![] : Fin 0 → Domain P i)

def reader (p e : Domain P i) : Prop :=
  ∀ᶠ k in 𝒰, ((P k).node i).sat (sample p k) (sample e k)

theorem sample_scope {p e : Domain P i} (hp : SigmaPullback (limitCut P i) (len e) p) :
    ∀ᶠ k in 𝒰, SigmaPullback ((P k).node i).cut (len (sample e k)) (sample p k) := by
  filter_upwards [(sample_sigma _ _ _).mp hp,sample_cut P i,sample_len e] with k hs hc hl
  rwa [hc,hl] at hs

theorem sample_ready {p e : Domain P i} (hp : Ready (limitCut P i) (len e) p) :
    ∀ᶠ k in 𝒰, Ready ((P k).node i).cut (len (sample e k)) (sample p k) := by
  filter_upwards [(sample_semisentence _ _).mp hp.1,sample_scope hp.2.1,sample_scope hp.2.2,
    sample_len e,sample_neg p] with k h1 h2 h3 hl hn
  rw [hl] at h1
  rw [hn] at h3
  exact ⟨h1,h2,h3⟩

theorem reader_bool (d : Bool) (p q e : Domain P i)
    (h : SigmaPullback (limitCut P i) (len e) (boolCode d p q)) :
    reader (boolCode d p q) e ↔ TruthOp d (reader p e) (reader q e) := by
  have he : reader (boolCode d p q) e ↔ ∀ᶠ k in 𝒰,
      TruthOp d (((P k).node i).sat (sample p k) (sample e k))
                (((P k).node i).sat (sample q k) (sample e k)) := by
    apply event_iff
    filter_upwards [sample_scope h,sample_bool d p q] with k hs hb
    rw [hb] at hs ⊢
    exact ((P k).node i).laws.boolean d _ _ _ hs
  rw [he]
  cases d
  · exact Ultrafilter.eventually_or
  · exact eventually_and

theorem reader_neg (p e : Domain P i) (h : Ready (limitCut P i) (len e) p) :
    reader (neg ℒₒᵣ p) e ↔ ¬ reader p e := by
  refine Iff.trans ?_ Ultrafilter.eventually_not
  apply event_iff
  filter_upwards [sample_ready h,sample_neg p] with k hs hn
  rw [hn]
  exact ((P k).node i).laws.negate _ _ hs

theorem reader_bounded (p e : Domain P i) (hb : IsBounded p)
    (h : SigmaPullback (limitCut P i) (len e) p) :
    reader p e ↔ BoundedSatisfied e p := by
  rw [sample_boundedSat]
  apply event_iff
  filter_upwards [sample_scope h,(sample_isBounded _).mp hb] with k hs ht
  exact ((P k).node i).laws.bounded _ _ ht hs

theorem sample_closed {e : Domain P i} (he : ClosedTerms e) :
    ∀ᶠ k in 𝒰, ClosedTerms (sample e k) := by
  have h := (los (isSemitermVec ℒₒᵣ).val ![len e,0,e]).mp (by simpa [ClosedTerms] using he)
  have h' : ∀ᶠ k in 𝒰, IsSemitermVec ℒₒᵣ (sample (len e) k)
      (sample (0:Domain P i) k) (sample e k) := by
    simpa [FirstOrder.Semiformula.Evalb] using h
  filter_upwards [h',sample_len e,sample_zero P i] with k hs hl hz
  rw [hl,hz] at hs
  exact hs

theorem reader_closes (P : Panel) (i : ℕ) : ClosesTerms (reader (P:=P) (i:=i)) := by
  intro p e he hp
  apply event_iff
  filter_upwards [sample_closed he, (sample_semiformula _ _).mp hp, sample_values 0 (len e) e,
    sample_zero P i,sample_subst e p,sample_len e] with k h1 h2 hv hz hs hl
  rw [hl] at h2
  rw [hv,hz,hs,hl]
  exact ((P k).node i).laws.terms _ _ h1 h2

end Compact

end TruthLib.RigidityArithmeticUpper.Tower
