module

public import TruthLib.Checker.FiniteTransfer
public import Foundation.FirstOrder.Incompleteness.Second

/-!
# What can be transferred, and what cannot

The old consistency statement remains unprovable in PA. On the other
hand, even the one-node proof of a fixed arithmetic axiom cannot always
be reused verbatim after changing the base.
-/

@[expose] public section
namespace TruthLib.Checker.Legacy
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

theorem standard_provable_iff (σ : ArithmeticSentence) : pa ⊢ σ ↔ 𝗣𝗔 ⊢ σ :=
  ⟨fun h ↦ Provable.sound ((provable_iff (V := ℕ) ⌜σ⌝).mp (internalize_provability h)),
   fun h ↦ Provable.sound ((provable_iff (V := ℕ) ⌜σ⌝).mpr (internalize_provability h))⟩

theorem modern_not_proves_legacy_consistency : 𝗣𝗔 ⊬ pa.consistent.val := by
  intro h
  apply consistent_unprovable 𝗣𝗔
  exact Entailment.WeakerThan.pbl (Entailment.K_left isigma1_proves_consistency_iff) ⨀ h

theorem legacy_not_proves_consistency : pa ⊬ pa.consistent.val :=
  fun h ↦ modern_not_proves_legacy_consistency ((standard_provable_iff _).mp h)

private def gapShape {ξ : Type} : {n : ℕ} → Semiformula ℒₒᵣ ξ n → Bool
  | _, .all φ => gapShape φ
  | _, .or _ (.exs (.rel _ _)) => true
  | _, _ => false

private lemma gapShape_close {ξ : Type} {n : ℕ} (φ : Semiformula ℒₒᵣ ξ n) :
    gapShape (∀¹* φ) = gapShape φ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allClosure_succ, ih]
    rfl

private lemma gapShape_minus {σ : ArithmeticSentence} (h : σ ∈ 𝗣𝗔⁻) :
    gapShape σ = false := by
  cases h with
  | equal _ h =>
    cases h with
    | funcExt f => exact (gapShape_close _).trans (by rfl)
    | relExt r => exact (gapShape_close _).trans (by rfl)
    | _ => rfl
  | _ => rfl

theorem gap_not_axiom : unboundedGap ∉ 𝗣𝗔 := by
  rintro (hm | ⟨φ,_,h⟩)
  · exact (by decide : true ≠ false) (gapShape_minus hm)
  · have e : (unboundedGap : Proposition ℒₒᵣ) = ((succInd φ).univCl : Proposition ℒₒᵣ) := by rw [h]
    rw [Semiformula.coe_univCl_eq_univCl', Semiformula.univCl'] at e
    have a := congrArg gapShape e
    rw [gapShape_close] at a
    exact (by decide : true ≠ false) a

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private lemma leaf_accepted_iff {T : ArithmeticTheory} [T.Δ₁] {p : V}
    (hp : IsFormula ℒₒᵣ p) : Proof T (axm {p} p) p ↔ p ∈ T.Δ₁Class := by
  constructor
  · intro h
    have H := (Derivation.case_iff.mp h.2).2
    rcases H with (⟨s,_,e,_⟩ | ⟨s,e,_⟩ | ⟨s,_,_,_,_,e,_⟩ | ⟨s,_,_,_,e,_⟩ |
      ⟨s,_,_,e,_⟩ | ⟨s,_,_,_,e,_⟩ | ⟨s,_,e,_⟩ | ⟨s,_,e,_⟩ | ⟨s,_,_,_,e,_⟩ |
      ⟨s,q,e,_,ha⟩)
    all_goals
      have hh := congrArg (fun d : V ↦ π₁ (π₂ (d - 1))) e
      simp [axm,axL,verumIntro,andIntro,orIntro,allIntro,exsIntro,wkRule,shiftRule,cutRule] at hh
    have he := congrArg (fun d : V ↦ π₂ (π₂ (d - 1))) e
    simp [axm] at he
    exact he.symm ▸ ha
  · intro ha
    exact ⟨by simp, Derivation.axm (by simp [hp]) (by simp) ha⟩

theorem same_number_fails (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    let p : V := ⌜unboundedGap⌝
    Proof pa (axm {p} p) p ∧ ¬ Proof 𝗣𝗔 (axm {p} p) p := by
  dsimp only
  have hf (σ : ArithmeticSentence) : IsFormula ℒₒᵣ (⌜σ⌝ : V) := by simp
  rw [leaf_accepted_iff (hf _), leaf_accepted_iff (hf _), Δ₁Class.mem_iff, Δ₁Class.mem_iff]
  exact ⟨.inl IsLegacyAxiom.addEqOfLt, gap_not_axiom⟩

theorem isigma1_proves_distinct_checkers :
    𝗜𝚺₁ ⊢ “∃ d p, !(proof pa).sigma d p ∧ ¬!(proof 𝗣𝗔).sigma d p” := by
  apply Arithmetic.complete.{0}
  intro W _ _
  simp [models_iff]
  let p : W := ⌜unboundedGap⌝
  refine ⟨axm {p} p, p, ?_⟩
  simpa [p] using same_number_fails W

end TruthLib.Checker.Legacy
