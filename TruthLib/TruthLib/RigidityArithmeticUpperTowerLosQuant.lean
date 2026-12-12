import TruthLib.RigidityArithmeticUpperTowerLosLocal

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

theorem reader_adjoin (p e x : Domain P i) :
    reader p (x ∷ e) ↔ ∀ᶠ k in 𝒰, ((P k).node i).sat (sample p k) (sample x k ∷ sample e k) := by
  apply event_iff
  filter_upwards [sample_adjoin x e] with k h
  rw [h]

theorem reader_exists (p e : Domain P i)
    (h : SigmaPullback (limitCut P i) (len e) (^∃ p)) :
    reader (^∃ p) e ↔ ∃ x, reader p (x ∷ e) := by
  have hfirst : reader (^∃ p) e ↔
      ∀ᶠ k in 𝒰, ∃ x, ((P k).node i).sat (sample p k) (x ∷ sample e k) := by
    apply event_iff
    filter_upwards [sample_scope h,sample_ex p] with k hs he
    rw [he] at hs ⊢
    exact ((P k).node i).laws.exists_ _ _ hs
  rw [hfirst]
  constructor
  · intro hex
    refine ⟨applyOp .pos ![p,e],(reader_adjoin _ _ _).mpr ?_⟩
    filter_upwards [hex,sample_op .pos ![p,e]] with k h hs
    rw [hs]
    exact Classical.epsilon_spec (p:=fun x => ((P k).node i).sat (sample p k) (x ∷ sample e k)) h
  · rintro ⟨x,hx⟩
    exact ((reader_adjoin _ _ _).mp hx).mono fun k hk => ⟨sample x k,hk⟩

theorem reader_forall (p e : Domain P i)
    (h : SigmaPullback (limitCut P i) (len e) (^∀ p)) :
    reader (^∀ p) e ↔ ∀ x, reader p (x ∷ e) := by
  have hfirst : reader (^∀ p) e ↔
      ∀ᶠ k in 𝒰, ∀ x, ((P k).node i).sat (sample p k) (x ∷ sample e k) := by
    apply event_iff
    filter_upwards [sample_scope h,sample_all p] with k hs he
    rw [he] at hs ⊢
    exact ((P k).node i).laws.forall_ _ _ hs
  rw [hfirst]
  constructor
  · intro h x
    exact (reader_adjoin _ _ _).mpr (h.mono fun k hk => hk (sample x k))
  · intro ha
    by_contra hn
    have he := Ultrafilter.eventually_not.mpr hn
    have hr := (reader_adjoin _ _ _).mp (ha (applyOp .neg ![p,e]))
    obtain ⟨k,hk,hnk,hsk⟩ := (he.and (hr.and (sample_op .neg ![p,e]))).exists
    rw [hsk] at hnk
    exact Classical.epsilon_spec
      (p:=fun x => ¬((P k).node i).sat (sample p k) (x ∷ sample e k)) (not_forall.mp hk) hnk

theorem reader_coded (P : Panel) (i : ℕ) :
    LocallyCoded (fun p : Domain P i => (ℒₒᵣ).IsSentence p ∧ reader p 0) := by
  intro b
  let d := applyOp .table ![b]
  refine ⟨d,?_⟩
  intro p hp
  have hbit := sample_bit p d
  have hs : (ℒₒᵣ).IsSentence p ↔ ∀ᶠ k in 𝒰,
      (ℒₒᵣ).IsSemisentence (sample (0 : Domain P i) k) (sample p k) := sample_semisentence 0 p
  change p ∈ d ↔ (ℒₒᵣ).IsSentence p ∧ reader p 0
  rw [hbit,hs]
  unfold reader
  rw [←eventually_and]
  apply event_iff
  have hd : ∀ᶠ k in 𝒰, sample d k =
      Classical.choose (((P k).node i).laws.coded (sample b k)) := sample_op .table ![b]
  filter_upwards [hd,sample_zero P i,(sample_lt _ _).mp hp] with k hk hz hp'
  rw [hk,hz]
  exact Classical.choose_spec (((P k).node i).laws.coded (sample b k)) _ hp'

theorem reader_laws (P : Panel) (i : ℕ) : Laws (limitCut P i) reader :=
  ⟨reader_bool,reader_neg,reader_exists,reader_forall,reader_bounded,reader_coded P i,reader_closes P i⟩

noncomputable def node (P : Panel) (i : ℕ) : Node where
  carrier := Domain P i
  cut := limitCut P i
  sat := reader
  laws := reader_laws P i

end Compact

end TruthLib.RigidityArithmeticUpper.Tower
