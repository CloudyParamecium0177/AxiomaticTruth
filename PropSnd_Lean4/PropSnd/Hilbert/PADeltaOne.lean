import PropSnd.Hilbert.PAInductionClosure
import Foundation.FirstOrder.Bootstrapping.Syntax.Theory

/-! The Δ₁ prover's PA axiom predicate, without the older upstream example axiom. -/
namespace PropSnd.Hilbert.PAInductionRecognizer
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Definability

private theorem generic_cast_le_rev {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗜𝚺₁]
    {a b : ℕ} (h : a ≤ b) : (a : M) ≤ (b : M) := Nat.cast_le.mpr h

theorem recognizes_iff_axiom (φ : SyntacticFormula ℒₒᵣ) :
    Recognizes (⌜φ⌝ : ℕ) ↔ ∃ σ ∈ InductionScheme ℒₒᵣ Set.univ, φ = σ := by
  constructor
  · rintro ⟨m, -, b, -, hp, hU, hsh, hbv, k, -, hk, hsubst⟩
    obtain ⟨γ, rfl⟩ := IsSemiformula.sound (L := ℒₒᵣ) hk
    obtain ⟨β, rfl⟩ := IsSemiformula.sound (L := ℒₒᵣ) (hbv ▸ hU.isSemiformula)
    have hβγ : (β ⇜ (fun i : Fin m ↦ (&i.val : SyntacticSemiterm ℒₒᵣ 0))) = succInd γ :=
      (FirstOrder.Semiformula.quote_inj_iff (V := ℕ) (L := ℒₒᵣ)).mp <| by
        simpa only [← standard_subst_fvarVec_quote, ← indBody_quote] using hsubst
    have hfree := noFreeFormula_of_shift β ((FirstOrder.Semiformula.quote_inj_iff (V := ℕ) (L := ℒₒᵣ)).mp (by
      rw [FirstOrder.Semiformula.quote_shift (V := ℕ) (L := ℒₒᵣ)]; exact hsh))
    refine ⟨(succInd γ).univCl, ⟨γ, Set.mem_univ γ, rfl⟩, ?_⟩
    rw [Semiformula.coe_univCl_eq_univCl']
    apply (FirstOrder.Semiformula.quote_inj_iff (V := ℕ) (L := ℒₒᵣ)).mp
    rw [hp, allPrefix_reopen_eq_univCl β hfree hbv]
    exact congrArg (fun a : SyntacticFormula ℒₒᵣ => (⌜a.univCl'⌝ : ℕ)) hβγ
  · rintro ⟨_, ⟨γ, _, rfl⟩, rfl⟩
    set χ := succInd γ
    let m := 0 + χ.fvSup
    let β : SyntacticSemiformula ℒₒᵣ m := Rew.fixitr 0 χ.fvSup ▹ χ
    have hb : (⌜χ.univCl'⌝ : ℕ) = allPrefix (⌜β⌝ : ℕ) m := by
      simpa only [natCast_nat] using (allPrefix_quote (M := ℕ) β).symm
    rw [Semiformula.coe_univCl_eq_univCl', hb]
    have hsub : subst ℒₒᵣ (fvarVec (m : ℕ)) (⌜β⌝ : ℕ) = indBody (⌜γ⌝ : ℕ) := by
      rw [standard_subst_fvarVec_quote, indBody_quote]
      exact congrArg (fun a : SyntacticFormula ℒₒᵣ => (⌜a⌝ : ℕ)) (reopen_fixitr χ)
    refine ⟨m, ?_, (⌜β⌝ : ℕ), ?_, rfl, ?_, ?_, ?_, (⌜γ⌝ : ℕ), ?_, by simp, hsub⟩
    · simpa only [natCast_nat] using generic_cast_le_rev (M := ℕ) (standard_index_le_allPrefix (⌜β⌝ : ℕ) m)
    · simpa only [natCast_nat] using generic_cast_le_rev (M := ℕ) (standard_le_allPrefix (⌜β⌝ : ℕ) m)
    · exact (FirstOrder.Semiformula.quote_isSemiformula (V := ℕ) β).isUFormula
    · rw [← FirstOrder.Semiformula.quote_shift (V := ℕ) (L := ℒₒᵣ)]
      congr 1
      exact Semiformula.rew_eq_self_of (fun _ => rfl)
        (by
          intro x hx
          have hbad : χ.univCl'.FVar? x := by simpa only [Semiformula.univCl', Semiformula.fvar?_univClosure, β] using hx
          have hf : χ.univCl'.freeVariables = ∅ := by simp
          simp [Semiformula.FVar?, hf] at hbad)
    · simpa [m, β] using exact_bv_fixitr χ
    · rw [hsub]
      exact le_indBody (⌜γ⌝ : ℕ)

set_option maxHeartbeats 500000 in
noncomputable def inductionSchemeDeltaOne : (InductionScheme ℒₒᵣ Set.univ).Δ₁ where
  ch := recognizesFormula
  mem_iff φ := by
    exact ((recognizes_defined (M := ℕ)).df ![⌜φ⌝]).trans (recognizes_iff_axiom φ)
  isDelta1 := HierarchySymbol.Semiformula.ProvablyProperOn.ofProperOn.{0} _ fun M _ _ =>
    (recognizes_defined (M := M)).proper

/-- The old Foundation PA presentation, now with an explicit checked Δ₁
recognizer, without importing Incompleteness.Examples. -/
noncomputable def paDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  (Theory.Δ₁.ofFinite _ PeanoMinus.finite).add inductionSchemeDeltaOne

end PropSnd.Hilbert.PAInductionRecognizer
