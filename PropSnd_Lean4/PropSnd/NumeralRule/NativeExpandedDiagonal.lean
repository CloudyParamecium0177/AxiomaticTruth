import PropSnd.NumeralRule.NativeExpandedTheory
import PropSnd.NumeralRule.PositiveHistoryObjectCutoffGate
import Foundation.FirstOrder.Bootstrapping.FixedPoint

/-! An alternative cutoff for the same existential rigidity theorem.
The marker is a checked proof of the particular Gödel sentence in the
expanded source presentation, not a contradiction proof for A_ω. -/
namespace PropSnd.NumeralRule.NativeExpanded
open LO LO.Entailment LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
attribute [local instance] languageCode languageDef baseDelta

/-- The checker is for the *expanded* finite-over-PA theory. -/
def detector : 𝚺₁.Semisentence 1 := base.provable
def G : Sentence ℒₒᵣ := fixedpoint (∼detector.val)
def targetNat : ℕ := ⌜lift G⌝

theorem targetNat_eq : targetNat = (⌜G⌝ : ℕ) := quote_lift G

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem detector_iff (x : V) :
    (V ⊧/![x] detector.val) ↔ base.Provable x :=
  (Theory.Provable.defined (T:=base) (V:=V)).df ![x]

theorem targetNat_eval :
    (V ⊧/![(targetNat:V)] detector.val) ↔ ∃ d : V, base.Proof d (⌜lift G⌝ : V) := by
  rw [detector_iff,targetNat,Sentence.coe_quote_eq_quote]
  rfl

theorem diagonal_pa :
    𝗣𝗔 ⊢ G ⭤ (∼detector.val)/[⌜G⌝] :=
  diagonal (T:=𝗣𝗔) (∼detector.val)

theorem diagonal_eval :
    (V ⊧ₘ G) ↔ ¬ (V ⊧/![(targetNat:V)] detector.val) := by
  have h := consequence_iff.mp (sound! diagonal_pa) V inferInstance
  rw [targetNat_eq,Sentence.coe_quote_eq_quote]
  simpa [models_iff,Matrix.constant_eq_singleton] using h

theorem lifted_unprovable : ¬ base ⊢ lift G := by
  intro h
  have hv : ℕ ⊧ₘ G := (FirstOrder.Semiformula.models_lMap
    (Φ:=incl) (s₂:=expanded Standard.StdT) (σ:=G)).mp (sound! h base_models_standard)
  apply (diagonal_eval (V:=ℕ)).mp hv
  rw [targetNat_eval]
  exact provable_iff_provable.mpr h

theorem no_standard_proof : ¬ base.Provable (⌜lift G⌝ : ℕ) :=
  fun h => lifted_unprovable (provable_iff_provable.mp h)

theorem standard_G : ℕ ⊧ₘ G := by
  apply (diagonal_eval (V:=ℕ)).mpr
  rw [targetNat_eval]
  exact no_standard_proof

def Detects (test : Program) : Prop :=
  ∀ (M : Type) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔],
    (∃ b : M, test.eval b = 1) ↔ M ⊧/![(targetNat:M)] detector.val

theorem Detects.exact_proof {test : Program} (h : Detects test) :
    (∃ b : V, test.eval b = 1) ↔ ∃ d : V, base.Proof d (⌜lift G⌝ : V) :=
  (h V).trans targetNat_eval

theorem Detects.std {test : Program} (h : Detects test) (n : ℕ) :
    (test.eval n : ℕ) ≠ 1 :=
  fun he => no_standard_proof (h.exact_proof (V:=ℕ) |>.mp ⟨n,he⟩)

theorem Detects.iff_G {test : Program} (h : Detects test) (T : V → Prop) :
    (expanded T).toStruc ⊧ cutoffNoHit test ↔ (expanded T).toStruc ⊧ lift G := by
  rw [cutoffNoHit_iff]
  have he : (expanded T).toStruc ⊧ lift G ↔ V ⊧ₘ G :=
    FirstOrder.Semiformula.models_lMap (Φ:=incl) (s₂:=expanded T)
  rw [he,diagonal_eval,←h V]
  exact not_exists.symm

theorem Detects.pa_noHit_iff_G {test : Program} (h : Detects test) :
    𝗣𝗔 ⊢ ((“∀ b, ¬!test.graph.val 1 b” : Sentence ℒₒᵣ) ⭤ G) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have he : (M ⊧ₘ (“∀ b, ¬!test.graph.val 1 b” : Sentence ℒₒᵣ)) ↔ M ⊧ₘ G := by
    rw [diagonal_eval,←h M]
    simp [models_iff,(Program.impl (V:=M) test).spec.iff,eq_comm]
  simpa [models_iff] using he

theorem Detects.not_proves_noHit {test : Program} (h : Detects test) :
    ¬ rigidityTheory ⊢ cutoffNoHit test := by
  intro hp
  have hg : rigidityTheory ⊢ lift G := by
    apply proveIn (Cbase_sub_CT0.trans Set.subset_union_left)
    intro M _ _ T _ hT
    exact (h.iff_G T).mp (sound! hp hT)
  exact lifted_unprovable (weakerThan_iff.mp base_equiv.symm.le hg)

end
end PropSnd.NumeralRule.NativeExpanded
