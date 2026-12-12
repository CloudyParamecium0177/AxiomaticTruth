import PropSnd.NumeralRule.PositiveHistorySatAgreement
import PropSnd.NumeralRule.FreeGenerator

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 900000

theorem literalRank_depth (base : Semisentence ℒₒᵣ 2) (i k w : V) :
    logicalDepth (Internal.atCode base i k w) = logicalDepth (FreeGenerator.p base i) := by
  rw [←FreeGenerator.atCode_eq,FreeGenerator.atCode,logicalDepth_replace,logicalDepth_replace]

private theorem freeRank_depth_step (base : Semisentence ℒₒᵣ 2) (i : V) :
    logicalDepth (FreeGenerator.p base i) ≤ logicalDepth (FreeGenerator.p base (i+1)) := by
  rw [FreeGenerator.p_succ]
  change logicalDepth (FreeGenerator.p base i) ≤ logicalDepth (Code.neg
    (Code.and (Code.neg (FreeGenerator.p base i)) (Code.neg (FreeGenerator.critical base (FreeGenerator.p base i)))))
  rw [logicalDepth_neg,logicalDepth_and,logicalDepth_neg,logicalDepth_neg]
  exact (le_add_of_nonneg_right (zero_le (1:V))).trans
    ((le_max_left _ _).trans ((le_add_of_nonneg_right (zero_le (1:V))).trans
      (le_add_of_nonneg_right (zero_le (1:V)))))

theorem literalRank_depth_bound (base : Semisentence ℒₒᵣ 2) (r : V) :
    ∀ i ≤ r, ∀ k w, logicalDepth (Internal.atCode base i k w) ≤ logicalDepth (FreeGenerator.p base r) := by
  have h (i : V) : ∀ n, i≤n → logicalDepth (FreeGenerator.p base i) ≤ logicalDepth (FreeGenerator.p base n) := by
    apply paInd
    · unfold FreeGenerator.p; arith_def
    · intro hi; rw [le_antisymm hi (zero_le _)]
    · intro n ih hi
      rcases lt_or_eq_of_le hi with hlt | eq
      · exact (ih (lt_succ_iff_le.mp hlt)).trans (freeRank_depth_step base n)
      · rw [eq]
  intro i hi k w
  rw [literalRank_depth]
  exact h i r hi

theorem localLiteralRank_agreement {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (base : Semisentence ℒₒᵣ 2) (r i k w : V) (hi : i ≤ r) :
    T (localSatInstanceP.eval ⟪logicalDepth (FreeGenerator.p base r),Internal.atCode base i k w⟫) ↔
      T (Internal.atCode base i k w) :=
  localSatInstance_agreement cl θ _ _ (Internal.sent_atCode base i k w)
    (literalRank_depth_bound base r i hi k w)

end PropSnd.NumeralRule.PositiveHistory
