import PropSnd.Hilbert.PAAxiomCases
import PropSnd.Definability.StandardSyntax

namespace PropSnd.Hilbert.PAInductionRecognizer
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗜𝚺₁]

private theorem allPrefixInv (b m : M) (hb : IsUFormula ℒₒᵣ b)
    (hs : shift ℒₒᵣ b = b) :
    IsUFormula ℒₒᵣ (allPrefix b m) ∧ shift ℒₒᵣ (allPrefix b m) = allPrefix b m ∧
      bv ℒₒᵣ (allPrefix b m) = bv ℒₒᵣ b - m := by
  let P (m : M) :=
    IsUFormula ℒₒᵣ (allPrefix b m) ∧ shift ℒₒᵣ (allPrefix b m) = allPrefix b m ∧
      bv ℒₒᵣ (allPrefix b m) = bv ℒₒᵣ b - m
  let Q (v : Fin 3 → M) :=
    IsUFormula ℒₒᵣ (allPrefix (v 1) (v 0)) ∧ shift ℒₒᵣ (allPrefix (v 1) (v 0)) = allPrefix (v 1) (v 0) ∧
      bv ℒₒᵣ (allPrefix (v 1) (v 0)) = v 2 - v 0
  let ψ : 𝚺₁.Semisentence 3 :=
    .mkSigma “m b u. ∃ r, !allPrefixGraph r b m ∧ !(isUFormula ℒₒᵣ).sigma r
      ∧ !(shiftGraph ℒₒᵣ) r r ∧ ∃ q, !(bvGraph ℒₒᵣ) q r ∧ !subDef q u m”
  have qd : 𝚺₁.Definable Q := HierarchySymbol.Defined.to_definable ψ (.mk fun x => by
    simp [Q, ψ, allPrefix_defined.iff, eq_comm])
  have pd : 𝚺₁-Predicate P := by
    have hs := HierarchySymbol.Definable.retractiont (h := qd) (f := (![ #0, &b, &(bv ℒₒᵣ b)] : Fin 3 → Semiterm ℒₒᵣ M 1))
    exact hs.of_iff (by intro v; simp [P,Q])
  change P m
  induction m using ISigma1.sigma1_succ_induction
  · exact pd
  case zero => exact ⟨by simpa using hb, by simpa using hs, by simp⟩
  case succ i ih =>
    obtain ⟨hi, hh, hbv⟩ := ih
    change IsUFormula ℒₒᵣ (allPrefix b (i+1)) ∧ _ ∧ _
    rw [allPrefix_succ]
    exact ⟨by simp [hi], by rw [shift_all hi, hh], by rw [bv_all hi, hbv, tsub_tsub]⟩

/-- Every accepted induction axiom code is genuinely a closed internal
arithmetic sentence, including when its matrix or prefix is nonstandard. -/
theorem recognizes_closed {p : M} (h : Recognizes p) : IsSemiformula ℒₒᵣ 0 p ∧ shift ℒₒᵣ p = p := by
  rcases h with ⟨m, -, b, -, rfl, hb, hs, hbv, -⟩
  obtain ⟨hU, he, hbound⟩ := allPrefixInv b m hb hs
  exact ⟨⟨hU, by rw [hbound, hbv]; simp⟩, he⟩

theorem paDeltaOne_axiom_closed {p : M}
    (h : letI := paDeltaOne; p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class) :
    IsSemiformula ℒₒᵣ 0 p ∧ shift ℒₒᵣ p = p := by
  rcases (mem_paDeltaOneClass_iff p).mp h with ⟨φ, _, rfl⟩ | hp
  · change IsSemiformula ℒₒᵣ 0 (⌜(Rewriting.emb φ : SyntacticFormula ℒₒᵣ)⌝ : M) ∧
      shift ℒₒᵣ (⌜(Rewriting.emb φ : SyntacticFormula ℒₒᵣ)⌝ : M) = ⌜(Rewriting.emb φ : SyntacticFormula ℒₒᵣ)⌝
    exact ⟨FirstOrder.Semiformula.quote_isSemiformula₀ _, by
      rw [← FirstOrder.Semiformula.quote_shift (L := ℒₒᵣ) (V := M), PropSnd.Definability.standardEmb_shift φ]⟩
  · exact recognizes_closed hp

end PropSnd.Hilbert.PAInductionRecognizer
