import TruthLib.RigidityArithmeticUpperPrefixPolarity
import TruthLib.RigidityArithmeticUpperPrefixCutTransport
import TruthLib.RigidityArithmeticUpperRelativeReadout

/-! Exact polarity duality in the genuine enriched Cut-language reader. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper TruthLib.RigidityArithmeticUpper.RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem old_rel {k r : M} (h : (ℒₒᵣ).IsRel k r) : CutLanguage.L.IsRel k r := by
  change (“k r. (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1)” : ArithmeticSemisentence 2).Evalb ![k,r] at h
  simp at h
  simp [Language.IsRel,Language.isRel,Language.LORDefinable.rel]
  tauto

theorem cut_old_neg {n p : M} (h : IsSemiformula ℒₒᵣ n p) :
    neg CutLanguage.L p = neg ℒₒᵣ p := by
  apply IsSemiformula.pi1_structural_induction (L := ℒₒᵣ)
    (P := fun _ p => neg CutLanguage.L p = neg ℒₒᵣ p) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · definability
  · intro n k r v hr hv; simp [hr,old_rel hr,CutLanguage.old_utermVec hv.isUTerm,hv.isUTerm]
  · intro n k r v hr hv; simp [hr,old_rel hr,CutLanguage.old_utermVec hv.isUTerm,hv.isUTerm]
  · simp
  · simp
  · intro n p q hp hq e₁ e₂
    rw [neg_and hp.isUFormula hq.isUFormula,neg_and (CutLanguage.old_semiformula hp).isUFormula
      (CutLanguage.old_semiformula hq).isUFormula,e₁,e₂]
  · intro n p q hp hq e₁ e₂
    rw [neg_or hp.isUFormula hq.isUFormula,neg_or (CutLanguage.old_semiformula hp).isUFormula
      (CutLanguage.old_semiformula hq).isUFormula,e₁,e₂]
  · intro n p hp e
    rw [neg_all hp.isUFormula,neg_all (CutLanguage.old_semiformula hp).isUFormula,e]
  · intro n p hp e
    rw [neg_ex hp.isUFormula,neg_ex (CutLanguage.old_semiformula hp).isUFormula,e]

variable (T : Theory CutLanguage.L) [T.Δ₁]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hT : ∀ q ∈ T.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))
local notation "Sat" => RelativeHenkinSatisfies T ι hι ind oracle

include hT hA h0 in
theorem cut_flip_satisfaction {v n p s : M} (hp : IsSemiformula ℒₒᵣ (n+len v) p) :
    Sat (wrap (flip v) (neg ℒₒᵣ p)) n s ↔ ¬ Sat (wrap v p) n s := by
  have hw := (wrap_semiformula v p n).mpr hp
  rw [flip_wrap_is_neg hp,←cut_old_neg hw]
  exact relativeHenkinSatisfies_neg_iff T ι hι ind oracle hT hA h0
    (CutLanguage.old_semiformula hw) s

end TruthLib.RigidityArithmeticUpper.InternalPrefix
