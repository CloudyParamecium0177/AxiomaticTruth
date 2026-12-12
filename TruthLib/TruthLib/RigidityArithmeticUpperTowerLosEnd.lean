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
variable {P : Panel} {i n : ℕ}

theorem sample_le (x y : Domain P i) :
    x ≤ y ↔ ∀ᶠ k in 𝒰, sample x k ≤ sample y k := by
  simp only [le_iff_lt_or_eq,Ultrafilter.eventually_or]
  exact or_congr (sample_lt x y) (sample_eq x y)

noncomputable def rise (x : Domain P i) : Domain P (i+1) :=
  project (up P i (sample x)) (hull_up P i (sample_mem x))

theorem sample_rise (x : Domain P i) :
    ∀ᶠ k in 𝒰, sample (rise x) k = ((P k).edge i).map (sample x k) :=
  sample_project _ _

theorem rise_coords (v : Fin n → Domain P i) :
    ∀ᶠ k in 𝒰, coords (rise ∘ v) k = ((P k).edge i).map ∘ coords v k := by
  have h : ∀ᶠ k in 𝒰, ∀ j, sample (rise (v j)) k = ((P k).edge i).map (sample (v j) k) :=
    eventually_all.mpr (fun j => sample_rise (v j))
  exact h.mono fun _ h => funext h

theorem rise_injective : Function.Injective (rise (P:=P) (i:=i)) := by
  intro x y he
  apply (sample_eq x y).mpr
  filter_upwards [sample_rise x,sample_rise y,(sample_eq _ _).mp he] with k hx hy h
  exact ((P k).edge i).map.emb_injective (hx.symm.trans (h.trans hy))

theorem rise_eval (φ : ArithmeticSemisentence n) (v : Fin n → Domain P i) :
    ((Domain P (i+1)) ⊧/(rise ∘ v) φ) ↔ (Domain P i) ⊧/v φ := by
  rw [los,los]
  apply event_iff
  filter_upwards [rise_coords v] with k h
  rw [h]
  exact map_eval _ ((P k).edge i).elem φ (coords v k)

theorem rise_func (f : (ℒₒᵣ).Func n) (v : Fin n → Domain P i) :
    rise (Tarski.Structure.func f v) = Tarski.Structure.func f (rise ∘ v) := by
  have hv (j : ℕ) (w : Fin n → Domain P j) :
      ∀ᶠ k in 𝒰, sample (Tarski.Structure.func f w) k = Tarski.Structure.func f (coords w k) := by
    cases f with
    | zero => exact sample_zero P j
    | one => exact sample_one P j
    | add => exact sample_add (w 0) (w 1)
    | mul => exact sample_mul (w 0) (w 1)
  apply (sample_eq _ _).mpr
  filter_upwards [sample_rise (Tarski.Structure.func f v),hv i v,hv (i+1) (rise ∘ v),rise_coords v]
    with k hr h1 h2 h3
  rw [hr,h1,h2,h3]
  exact ((P k).edge i).map.emb.func' f (coords v k)

theorem rise_rel (r : (ℒₒᵣ).Rel n) (v : Fin n → Domain P i) :
    Tarski.Structure.rel r (rise ∘ v) ↔ Tarski.Structure.rel r v := by
  simpa [FirstOrder.Semiformula.Evalb,FirstOrder.Semiformula.eval_rel,Function.comp_def] using
    rise_eval (FirstOrder.Semiformula.rel r FirstOrder.Semiterm.bvar) v

noncomputable def riseEmbedding (P : Panel) (i : ℕ) : Domain P i ↪ₛ[ℒₒᵣ] Domain P (i+1) where
  toFun := rise
  toFun_inj := rise_injective
  func' := rise_func
  rel' := fun r v => (rise_rel r v).mpr
  rel_inv' := fun r v => (rise_rel r v).mp

/-- The hull contains an inverse row for each selected target row.
On all coordinates where the target is below the old bound, that
row is a true preimage; no global surjectivity is used. -/
theorem rise_initial (x : Domain P i) (y : Domain P (i+1)) (hy : y < rise x) :
    ∃ z, rise z = y := by
  let z := project (down P i (sample y)) (hull_down P i (sample_mem y))
  refine ⟨z,(sample_eq _ _).mpr ?_⟩
  have hz : ∀ᶠ k in 𝒰, sample z k = down P i (sample y) k := sample_project _ _
  filter_upwards [sample_rise z, hz, sample_rise x, (sample_lt _ _).mp hy] with k hr hd hx h
  rw [hx] at h
  rw [hr,hd]
  exact Classical.epsilon_spec (p:=fun a => ((P k).edge i).map a = sample y k)
    (((P k).edge i).map.mem_range_of_lt h)

noncomputable def riseEnd (P : Panel) (i : ℕ) : Domain P i ⊆ₑ Domain P (i+1) :=
  EndExtension.ofInitial (riseEmbedding P i) rise_initial

theorem rise_elementary (P : Panel) (i : ℕ) :
    IsElementary (fun {_} _ => True) (riseEnd P i).emb := by
  apply IsElementary.of_rew
  intro n m φ _ ω v
  exact rise_eval (ω ▹ φ) v

end Compact

end TruthLib.RigidityArithmeticUpper.Tower
