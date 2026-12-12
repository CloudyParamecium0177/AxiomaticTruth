import TruthLib.RigidityArithmeticUpperSatMergeInvariant
import TruthLib.RigidityArithmeticUpperPrefixMergeInduction

/-! Exact lower rank inheritance for both operands of the actual
stable merge. Thus admissibility of a merged node cannot hide an
out-of-cutoff child merely because rank upper bounds were nonsharp. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem merge_blocks_lower {b v w : M} (hb : b=0 ∨ b=1) (hv : Bits v) (hw : Bits w)
    (hV : v=0 ∨ v.[0]=b) (hW : w=0 ∨ w.[0]=b) :
    blocks v ≤ blocks (tags (schedule v w)) ∧ blocks w ≤ blocks (tags (schedule v w)) := by
  suffices ∀ n b v w : M, len v+len w=n → (b=0 ∨ b=1) → Bits v → Bits w →
      (v=0 ∨ v.[0]=b) → (w=0 ∨ w.[0]=b) →
      blocks v ≤ blocks (tags (schedule v w)) ∧ blocks w ≤ blocks (tags (schedule v w))
    from this (len v+len w) b v w rfl hb hv hw hV hW
  apply ISigma1.pi1_order_induction
  · unfold Bits
    definability
  · intro n ih b v w hn hb hv hw hV hW
    by_cases hz : v=0 ∧ w=0
    · simp [hz.1,hz.2]
    have hp : 0 < run b v+run b w := by
      by_cases h₀ : v=0
      · have h₁ : w≠0 := fun h => hz ⟨h₀,h⟩
        simpa [h₀] using run_pos_of_head h₁ (hW.resolve_left h₁)
      · exact (run_pos_of_head h₀ (hV.resolve_left h₀)).trans_le (le_add_right le_rfl)
    let v' := rest b v
    let w' := rest b w
    have len_eq : n = (len v'+len w')+(run b v+run b w) := by
      rw [←hn]
      nth_rw 1 [len_eq_runs_add_tail b v,len_eq_runs_add_tail b w]
      dsimp [v',w']
      ac_rfl
    have hlt : len v'+len w' < n := by
      rw [len_eq]
      exact lt_add_of_pos_right _ hp
    obtain ⟨b',hflip,hb'⟩ : ∃ b' : M, ((b=0 ∧ b'=1) ∨ (b=1 ∧ b'=0)) ∧ (b'=0 ∨ b'=1) := by
      rcases hb with rfl | rfl
      · exact ⟨1,Or.inl ⟨rfl,rfl⟩,Or.inr rfl⟩
      · exact ⟨0,Or.inr ⟨rfl,rfl⟩,Or.inl rfl⟩
    have hV' : PhaseAdmitted b' (blocks v) v' :=
      phaseAdmitted_down hflip ⟨hv,hV,(lt_add_one _).le⟩
    have hW' : PhaseAdmitted b' (blocks w) w' :=
      phaseAdmitted_down hflip ⟨hw,hW,(lt_add_one _).le⟩
    obtain ⟨hleV,hleW⟩ := ih _ hlt b' v' w' rfl hb' hV'.1 hW'.1 hV'.2.1 hW'.2.1
    let t := tags (schedule v w)
    have hRun : 0 < run b t := by rwa [merge_run_exact hV]
    have hnon : t ≠ 0 := by intro he; simp [he] at hRun
    have hHead : t.[0]=b := run_initial b t 0 hRun
    have hbEq := blocks_rest_match hnon hHead
    change blocks t = blocks (rest b (tags (schedule v w)))+1 at hbEq
    rw [merge_tail_tags hV hW] at hbEq
    change blocks v ≤ blocks t ∧ blocks w ≤ blocks t
    rw [hbEq]
    constructor
    · by_cases hx : v=0
      · simp [hx]
      · rw [blocks_rest_match hx (hV.resolve_left hx)]
        simpa [add_comm] using add_le_add_right hleV (1:M)
    · by_cases hx : w=0
      · simp [hx]
      · rw [blocks_rest_match hx (hW.resolve_left hx)]
        simpa [add_comm] using add_le_add_right hleW (1:M)

end TruthLib.RigidityArithmeticUpper.SatBlock
