import TruthLib.RigidityArithmeticUpperSatNegInductionCode

/-! Negation agrees with the actual literal Sat_a whenever both
codes belong to its cutoff. Induction is in the relative target on
an actual source-internal PA induction code. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false
set_option maxHeartbeats 750000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (U : Theory CutLanguage.L) [U.Δ₁] [𝗘𝗤 CutLanguage.L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
variable (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle

include ax hDiag in
theorem literalCutSat_neg_ind_step (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    (∀ q : D, @LT.lt D (Ar).toLT q p → ∀ f : D, SigmaPullback (point a) (len f) q → SigmaPullback (point a) (len f) (neg ℒₒᵣ q) →
      (Lc a q f ↔ ¬ Lc a (neg ℒₒᵣ q) f)) →
    SigmaPullback (point a) (len e) p → SigmaPullback (point a) (len e) (neg ℒₒᵣ p) →
    (Lc a p e ↔ ¬ Lc a (neg ℒₒᵣ p) e) := by
  letI := Ar
  letI := Pm
  intro ih h h'
  by_cases hb : IsBounded p
  · exact literalCutSat_neg_bounded U ax ι hι ind oracle hU hA h0 hDiag a p e h.1 hb
  rcases IsSemiformula.case_iff.mp h.1 with ⟨k,s,w,hs,hw,rfl⟩ | ⟨k,s,w,hs,hw,rfl⟩ | rfl | rfl |
    ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · exact (hb IsBounded.rel).elim
  · exact (hb IsBounded.nrel).elim
  · exact (hb IsBounded.verum).elim
  · exact (hb IsBounded.falsum).elim
  · have eNeg := neg_and hp.isUFormula hq.isUFormula
    rw [eNeg] at h' ⊢
    obtain ⟨hp₀,hq₀⟩ := sigmaPullback_bool_children true h
    obtain ⟨hp₁,hq₁⟩ := sigmaPullback_bool_children false h'
    have i₁ := ih p (lt_K!_left p q) e hp₀ hp₁
    have i₂ := ih q (lt_K!_right p q) e hq₀ hq₁
    have h₀ := literalCutSat_boolean_of_parent U ax ι hι ind oracle hU hA h0 hDiag true a p q e h
    have h₁ := literalCutSat_boolean_of_parent U ax ι hι ind oracle hU hA h0 hDiag false a (neg ℒₒᵣ p) (neg ℒₒᵣ q) e h'
    simp [boolCode,TruthOp] at h₀ h₁
    rw [h₀,h₁,i₁,i₂]
    exact ⟨fun ⟨hl,hr⟩ h => h.elim hl hr, fun h =>
      ⟨(fun hq => h (Or.inl hq)), (fun hq => h (Or.inr hq))⟩⟩
  · have eNeg := neg_or hp.isUFormula hq.isUFormula
    rw [eNeg] at h' ⊢
    obtain ⟨hp₀,hq₀⟩ := sigmaPullback_bool_children false h
    obtain ⟨hp₁,hq₁⟩ := sigmaPullback_bool_children true h'
    have i₁ := ih p (lt_or_left p q) e hp₀ hp₁
    have i₂ := ih q (lt_or_right p q) e hq₀ hq₁
    have h₀ := literalCutSat_boolean_of_parent U ax ι hι ind oracle hU hA h0 hDiag false a p q e h
    have h₁ := literalCutSat_boolean_of_parent U ax ι hι ind oracle hU hA h0 hDiag true a (neg ℒₒᵣ p) (neg ℒₒᵣ q) e h'
    simp [boolCode,TruthOp] at h₀ h₁
    rw [h₀,h₁,i₁,i₂]
    refine ⟨fun h ⟨hl,hr⟩ => h.elim (fun hn => hn hl) (fun hn => hn hr), ?_⟩
    intro he
    by_cases hl : Lc a (neg ℒₒᵣ p) e
    · exact Or.inr (fun hr => he ⟨hl,hr⟩)
    · exact Or.inl hl
  · exact literalCutSat_neg_all U ax ι hι ind oracle hU hA h0 hDiag a p e h h'
  · exact literalCutSat_neg_ex U ax ι hι ind oracle hU hA h0 hDiag a p e h h'

include ax hDiag in
theorem literalCutSat_neg_of_both_admitted (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    SigmaPullback (point a) (len e) p → SigmaPullback (point a) (len e) (neg ℒₒᵣ p) →
      (Lc a p e ↔ ¬ Lc a (neg ℒₒᵣ p) e) := by
  letI := Ar
  letI := Pm
  intro hp hn
  have hR := negIndCode_readout U ax ι hι ind oracle hU hA h0 hDiag a
  have h := relative_target_induction U ax ι hι ind oracle hU hA h0 (negIndCode_closed a)
  have h0' : S (negIndCode a) 1 (ppair (0:D).val 0) := (hR 0).mpr (by
    intro q f hlt
    simp at hlt)
  have hs (t : D) : S (negIndCode a) 1 (ppair t.val 0) → S (negIndCode a) 1 (ppair (t+1).val 0) := by
    rw [hR t,hR (t+1)]
    intro ih q f hlt h₁ h₂
    rcases (lt_succ_iff_le.mp hlt : q=t ∨ @LT.lt D (Ar).toLT q t) with rfl | hlt'
    · exact literalCutSat_neg_ind_step U ax ι hι ind oracle hU hA h0 hDiag a q f
        (fun r hr g => ih r g hr) h₁ h₂
    · exact ih q f hlt' h₁ h₂
  have hpSucc : @LT.lt D (Ar).toLT p (p+1) := lt_succ_iff_le.mpr (Or.inl rfl)
  exact (hR (p+1)).mp (h h0' hs (p+1)) p e hpSucc hp hn

end TruthLib.RigidityArithmeticUpper.SatBlock
