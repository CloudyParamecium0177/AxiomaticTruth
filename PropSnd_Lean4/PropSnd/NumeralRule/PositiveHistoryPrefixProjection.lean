import PropSnd.NumeralRule.WitnessVectorBooleanProjection
import PropSnd.NumeralRule.PositiveHistoryLiteralPrefix

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic Classical
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

local instance vectorBase_def_prefix : Language.DefinableRel ℒₒᵣ (VBase (V:=V)) := by
  refine ⟨Rewriting.emb vectorNamedProvability,?_⟩
  intro v
  have he : (![v 0,v 1] : Fin 2 → V) = v := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun j => Fin.elim0 j) j
  rw [Semiformula.Evalm,Semiformula.eval_emb]
  change Semiformula.Evalbm V v vectorNamedProvability ↔
    Semiformula.Evalbm V ![v 0,v 1] vectorNamedProvability
  rw [he]

/-- Ordinary provability projection from the actual L_z for every
internal prefix length, including nonstandard. The induction is over
an arithmetic proof predicate and exact executable codes, not U. -/
theorem vector_signedPrefix_project (K z : V) :
    ∀ n i, i < n → Sent i → VBase K (signedPrefix n z) → VBase K (literal z i) := by
  apply paInd
  · unfold signedPrefix literal
    arith_def
  · intro i hi _
    exact ((zero_le i).not_gt hi).elim
  · intro n ih i hi hsent hK
    rw [signedPrefix_succ] at hK
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with ht|rfl
    · apply ih i ht hsent
      by_cases hn : Sent n
      · rw [if_pos hn] at hK
        exact vector_base_and_projection true hK
      · rwa [if_neg hn] at hK
    · rw [if_pos hsent] at hK
      exact vector_base_and_projection false hK

theorem vector_literal_of_prefix_entry {K n z i : V}
    (h : hasEntry K (signedPrefix n z)) (hi : i < n) (hs : Sent i) : VBase K (literal z i) :=
  vector_signedPrefix_project K z n i hi hs (vector_base_of_entry h)

end PropSnd.NumeralRule.PositiveHistory
