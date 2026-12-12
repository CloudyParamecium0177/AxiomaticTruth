import TruthLib.RigidityArithmeticUpperTowerTraceCodes

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

namespace Trace
open ATPortableBounded
open ATPortableBounded.GroundTrace (bv bin atom prop ValueRow TermRow FormulaRow Computes)
set_option maxHeartbeats 1350000
set_option maxRecDepth 2600
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem closed_zero (k : M) : (ℒₒᵣ).IsClosedSemiterm k (𝟎:M) := by
  apply Language.IsClosedSemiterm.of_termShift_eq (by simp)
  rw [qqZero_eq_qqFunc]; simp

theorem closed_one (k : M) : (ℒₒᵣ).IsClosedSemiterm k (𝟏:M) := by
  apply Language.IsClosedSemiterm.of_termShift_eq (by simp)
  rw [qqOne_eq_qqFunc]; simp

theorem closed_add {k t u : M} (ht : (ℒₒᵣ).IsClosedSemiterm k t)
    (hu : (ℒₒᵣ).IsClosedSemiterm k u) : (ℒₒᵣ).IsClosedSemiterm k (t ^+ u) := by
  apply Language.IsClosedSemiterm.of_termShift_eq
  · simp [qqAdd,ht.isSemiterm,hu.isSemiterm]
  · simp [qqAdd,ht.isSemiterm.isUTerm,hu.isSemiterm.isUTerm,ht.termShift_eq,hu.termShift_eq]

theorem closed_mul {k t u : M} (ht : (ℒₒᵣ).IsClosedSemiterm k t)
    (hu : (ℒₒᵣ).IsClosedSemiterm k u) : (ℒₒᵣ).IsClosedSemiterm k (t ^* u) := by
  apply Language.IsClosedSemiterm.of_termShift_eq
  · simp [qqMul,ht.isSemiterm,hu.isSemiterm]
  · simp [qqMul,ht.isSemiterm.isUTerm,hu.isSemiterm.isUTerm,ht.termShift_eq,hu.termShift_eq]

/-- An external finite-row predicate is not used as an induction
parameter: the table consists of three arithmetic elements. -/
theorem values (T : GroundTrace.Table M)
    (ok : ∀ t v, T.seen 0 t v → ValueRow T t v) :
    ∀ t v, T.seen 0 t v → (ℒₒᵣ).IsClosedSemiterm 0 t ∧ termVal 0 t = v := by
  intro t
  induction t using ISigma1.pi1_order_induction
  · simp only [GroundTrace.Table.seen,pair_eq,Language.IsClosedSemiterm]
    definability
  case ind t ih =>
    intro v hv
    rcases ok t v hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨a,b,u,w,ha,hb,h⟩
    · rw [zero_code]; exact ⟨closed_zero _,by simp⟩
    · rw [one_code]; exact ⟨closed_one _,by simp⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨ha',hu⟩ := ih a (by rw [add_code]; simp) _ ha
      obtain ⟨hb',hw⟩ := ih b (by rw [add_code]; simp) _ hb
      rw [add_code]
      exact ⟨closed_add ha' hb',by simp [ha'.isSemiterm.isUTerm,hb'.isSemiterm.isUTerm,hu,hw]⟩
    · obtain ⟨ha',hu⟩ := ih a (by rw [mul_code]; simp) _ ha
      obtain ⟨hb',hw⟩ := ih b (by rw [mul_code]; simp) _ hb
      rw [mul_code]
      exact ⟨closed_mul ha' hb',by simp [ha'.isSemiterm.isUTerm,hb'.isSemiterm.isUTerm,hu,hw]⟩

theorem value {t v : M} (h : GroundTrace.Eval t v) :
    (ℒₒᵣ).IsClosedSemiterm 0 t ∧ termVal 0 t = v := by
  obtain ⟨T,hT,ok⟩ := h
  exact values T ok _ _ hT
end Trace

end TruthLib.RigidityArithmeticUpper.Tower
