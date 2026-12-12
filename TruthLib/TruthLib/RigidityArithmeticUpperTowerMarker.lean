import TruthLib.RigidityArithmeticUpperTowerCT0
import TruthLib.RigiditySlotConcreteCutoff

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open TruthLib.RigidityFullReflection (omega PA_subset_omega)
open TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal
attribute [local irreducible] proofMatrix stageCut

/-- Gödel's argument for the slot numbering, not for an extensionally
equivalent but differently enumerated proof checker. -/
theorem arithmetic_marker :
    ∃ (M : Type) (_ : ORingStructure M), M↓[ℒₒᵣ] ⊧* omega ∧
      M↓[ℒₒᵣ] ⊧ (∼stageCutCon : ArithmeticSentence) := by
  classical
  by_contra h
  apply omega_not_prove_stageCutCon
  let : 𝗣𝗔 ⪯ omega := WeakerThan.ofSubset PA_subset_omega
  let : 𝗘𝗤 ℒₒᵣ ⪯ omega := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance inferInstance
  apply complete omega
  intro M _ hM
  by_contra hn
  exact h ⟨M,inferInstance,hM,by simpa [models_iff] using hn⟩

variable {M N : Type} [ORingStructure M] [ORingStructure N]

/-- A purely arithmetic property of this very number. -/
def FirstHit (b : M) : Prop :=
  (M ⊧/![b] stageCut.val) ∧ ∀ y < b, ¬M ⊧/![y] stageCut.val

theorem FirstHit.portable {b : M} (h : FirstHit b) :
    portableStageCut.holds ![b] ∧ ∀ y < b, ¬portableStageCut.holds ![y] :=
  ⟨(portableStageCut_exact M b).mpr h.1, fun y hy h' =>
    h.2 y hy ((portableStageCut_exact M y).mp h')⟩

theorem slot_end_absolute (e : M ⊆ₑ N) (x : M) :
    (M ⊧/![x] stageCut.val) ↔ (N ⊧/![e x] stageCut.val) := by
  have hφ := Bounding.Hierarchy.zero_iff_bounded.mp stageCut.sigma_prop
  have he : e.emb ∘ (Empty.elim : Empty → M) = (Empty.elim : Empty → N) := by
    funext x
    exact x.elim
  simpa [Semiformula.Evalb, Matrix.comp_vecCons'', he] using
    (Bounding.bounded_absolute e.emb hφ (![x] : Fin 1 → M) (Empty.elim : Empty → M))

/-- The same least witness survives in either direction along the
arithmetic end embedding; no truth agreement is required. -/
theorem firstHit_end_iff (e : M ⊆ₑ N) (x : M) : FirstHit (e x) ↔ FirstHit x := by
  constructor
  · intro h
    exact ⟨(slot_end_absolute e x).mpr h.1,fun y hy h' =>
      h.2 (e y) (e.emb_lt_emb.mpr hy) ((slot_end_absolute e y).mp h')⟩
  · intro h
    refine ⟨(slot_end_absolute e x).mp h.1,?_⟩
    intro y hy h'
    obtain ⟨z,rfl⟩ := e.mem_range_of_lt hy
    exact h.2 z (e.emb_lt_emb.mp hy) ((slot_end_absolute e z).mpr h')

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem FirstHit.unique {b c : M} (hb : FirstHit b) (hc : FirstHit c) : b = c := by
  rcases lt_trichotomy b c with h|h|h
  · exact (hc.2 b h hb.1).elim
  · exact h
  · exact (hb.2 c h hc.1).elim

theorem FirstHit.large {b : M} (h : FirstHit b) (n : ℕ) : (n : M) < b := by
  have ne (k : ℕ) : (k : M) ≠ b := by
    intro he
    exact stageCut_no_standard_hit k (he.symm ▸ h.1)
  induction n with
  | zero => exact lt_of_le_of_ne (by simp) (ne 0)
  | succ n ih => exact lt_of_le_of_ne (by rw [Nat.cast_succ]; exact lt_iff_succ_le.mp ih) (ne _)

theorem FirstHit.checker {b : M} (h : FirstHit b) :
    ∃ d w : M, b = ⟪d,w⟫ ∧
      (M ⊧/![w,d,⌜(⊥ : ArithmeticSentence)⌝] proofMatrix.val) ∧
      Proof TruthLib.RigidityFullReflection.RigidityCompactStages.slotLiteralFinal.theory d (⌜(⊥ : ArithmeticSentence)⌝ : M) := by
  obtain ⟨d,w,he,hw⟩ := (stageCut_eval b).mp h.1
  exact ⟨d,w,he,hw,(proof_iff_matrix _ _).mpr ⟨w,hw⟩⟩

theorem firstHit_of_marker (h : M↓[ℒₒᵣ] ⊧ (∼stageCutCon : ArithmeticSentence)) :
    ∃ b : M, FirstHit b := by
  have he : ∃ k : M, M ⊧/![k] stageCut.val := by
    simpa [stageCutCon, models_iff, Semiformula.Evalb] using h
  exact stageCut_exists_least (stageCut_some_iff.mp he)

end TruthLib.RigidityArithmeticUpper.Tower
