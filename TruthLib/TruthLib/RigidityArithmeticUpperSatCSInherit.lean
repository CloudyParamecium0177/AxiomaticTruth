import TruthLib.RigidityArithmeticUpperSatBooleanCS
import TruthLib.RigidityArithmeticUpperSatQuantifierBounded
import TruthLib.RigidityArithmeticUpperSatMergeRankLower

/-! Exact input scope inheritance for the literal classifier, and
the full literal ∧, ∨, and ∃ clauses at their admitted parent. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem sigmaPullback_bounded {a n p : M} (hp : IsSemiformula ℒₒᵣ n p) (hb : IsBounded p) :
    SigmaPullback a n p :=
  ⟨hp,by simp [compile_bounded hp hb,leaf,sigmaRank]⟩

theorem sigmaPullback_bool_children (meet : Bool) {a n p q : M}
    (h : SigmaPullback a n (boolCode meet p q)) :
    SigmaPullback a n p ∧ SigmaPullback a n q := by
  have hbase := h.1
  have ⟨hp,hq⟩ : IsSemiformula ℒₒᵣ n p ∧ IsSemiformula ℒₒᵣ n q := by
    cases meet <;> simpa [boolCode] using hbase
  by_cases hb : IsBounded (boolCode meet p q)
  · have hbb : IsBounded p ∧ IsBounded q := by cases meet <;> simpa [boolCode] using hb
    exact ⟨sigmaPullback_bounded hp hbb.1,sigmaPullback_bounded hq hbb.2⟩
  · let v := π₁ (π₁ (compile n p))
    let w := π₁ (π₁ (compile n q))
    have hP := compile_stateView hp
    have hQ := compile_stateView hq
    have h₀ : v.[0]=0 := hP.2.2.1
    have h₁ : w.[0]=0 := hQ.2.2.1
    have hn : π₁ (π₁ (compile n (boolCode meet p q))) = tags (schedule v w) := by
      rw [boolCode_compile meet hp hq]
      simp only [favorBounded,ite_eq_right hb,joins,sigJoin,joinData,pi₁_pair,v,w]
    have hh : (π₁ (π₁ (compile n (boolCode meet p q)))).[0]=0 :=
      (compile_stateView h.1).2.2.1
    have hphase := h.2
    rw [sigmaRank,ite_eq_left (Or.inr hh),hn] at hphase
    obtain ⟨hbk,hbl⟩ := merge_blocks_lower (Or.inl (rfl : (0:M)=0)) hP.1.1 hQ.1.1 (Or.inr h₀) (Or.inr h₁)
    refine ⟨⟨hp,?_⟩,⟨hq,?_⟩⟩
    · change sigmaRank v ≤ a
      rw [sigmaRank,ite_eq_left (Or.inr h₀)]
      exact hbk.trans hphase
    · change sigmaRank w ≤ a
      rw [sigmaRank,ite_eq_left (Or.inr h₁)]
      exact hbl.trans hphase

theorem sigmaPullback_ex_child {a n p : M} (h : SigmaPullback a n (^∃ p)) :
    SigmaPullback a (n+1) p := by
  have hp := IsSemiformula.exs.mp h.1
  by_cases hb : IsBounded (^∃ p)
  · exact sigmaPullback_bounded hp (boundedSat_native_ex (e := (0:M)) hb).1
  · let v := π₁ (π₁ (compile (n+1) p))
    have hv : v.[0]=0 := (compile_stateView hp).2.2.1
    have he : π₁ (π₁ (compile n (^∃p))) = 0 ∷ v := by
      rw [compile_exs hp.isUFormula]
      simp only [favorBounded,ite_eq_right hb,bindSig,prepend,pi₁_pair,v]
    have hc := h.2
    rw [he] at hc
    exact ⟨hp,(sigmaRank_le_cons_of_zero hv).trans hc⟩

theorem sigmaPullback_all_child_pi {a n p : M} (hb : ¬IsBounded (^∀ p))
    (h : SigmaPullback (a+1) n (^∀ p)) : PiPullback a (n+1) p := by
  have hp := IsSemiformula.all.mp h.1
  let v := π₁ (π₂ (compile (n+1) p))
  have hv : Bits v := (compile_stateView hp).2.1.1
  have hv' : v=0 ∨ v.[0]=1 := (compile_stateView hp).2.2.2
  have he : π₁ (π₁ (compile n (^∀p))) = 0 ∷ (1 ∷ v) := by
    rw [compile_all hp.isUFormula]
    simp [favorBounded,hb,bindPi,prepend,canon,canonData,joinData,tags_schedule_dummy,v]
  have h₀ := h.2
  rw [he] at h₀
  have ht : Bits (0 ∷ (1 ∷ v)) := (bits_adjoin _ _).mpr
    ⟨Or.inl rfl,(bits_adjoin _ _).mpr ⟨Or.inr rfl,hv⟩⟩
  have hP := (sigmaRank_cutoff ht).mp h₀
  rw [rest_cons_match,rest_of_mismatch (by simp)] at hP
  exact ⟨hp,(piRank_le_cons_of_piFirst hv').trans hP⟩

theorem nonbounded_ex_not_at_zero {n p : M} (hb : ¬IsBounded (^∃ p))
    (h : SigmaPullback 0 n (^∃ p)) : False := by
  have hp := IsSemiformula.exs.mp h.1
  let v := π₁ (π₁ (compile (n+1) p))
  have hv : Bits v := (compile_stateView hp).1.1
  have hc : π₁ (π₁ (compile n (^∃ p))) = 0 ∷ v := by
    rw [compile_exs hp.isUFormula]
    simp only [favorBounded,ite_eq_right hb,bindSig,prepend,pi₁_pair,v]
  have ht := h.2
  rw [hc,le_zero_iff] at ht
  have hz := (sigmaRank_zero_iff ((bits_adjoin _ _).mpr ⟨Or.inl rfl,hv⟩)).mp ht
  simp at hz

theorem nonbounded_all_not_at_zero {n p : M} (hb : ¬IsBounded (^∀ p))
    (h : SigmaPullback 0 n (^∀ p)) : False := by
  have hp := IsSemiformula.all.mp h.1
  let v := π₁ (π₂ (compile (n+1) p))
  have hv : Bits v := (compile_stateView hp).2.1.1
  have hc : π₁ (π₁ (compile n (^∀ p))) = 0 ∷ (1 ∷ v) := by
    rw [compile_all hp.isUFormula]
    simp [favorBounded,hb,bindPi,prepend,canon,canonData,joinData,tags_schedule_dummy,v]
  have ht := h.2
  rw [hc,le_zero_iff] at ht
  have hbv := (bits_adjoin (1:M) v).mpr ⟨Or.inr rfl,hv⟩
  have hz := (sigmaRank_zero_iff ((bits_adjoin _ _).mpr ⟨Or.inl rfl,hbv⟩)).mp ht
  simp at hz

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
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle

include ax hDiag in
theorem literalCutSat_boolean_of_parent (meet : Bool) (a : M) (p q e : D) :
    letI := Ar
    letI := Pm
    SigmaPullback (point a) (len e) (boolCode meet p q) →
      (Lc a (boolCode meet p q) e ↔ TruthOp meet (Lc a p e) (Lc a q e)) := by
  letI := Ar
  letI := Pm
  intro h
  obtain ⟨hp,hq⟩ := sigmaPullback_bool_children meet h
  exact literalCutSat_boolean U ax ι hι ind oracle hU hA h0 hDiag meet a p q e hp hq

include ax hDiag in
theorem literalCutSat_exists_of_parent (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    SigmaPullback (point a) (len e) (^∃ p) →
      (Lc a (^∃ p) e ↔ ∃ x : D, Lc a p (x ∷ e)) := by
  letI := Ar
  letI := Pm
  intro h
  have hp := IsSemiformula.exs.mp h.1
  by_cases hb : IsBounded (^∃ p)
  · exact literalCutSat_bounded_exists U ax ι hι ind oracle hU hA h0 hDiag a p e hp hb
  rcases zero_or_succ a with rfl | ⟨a,rfl⟩
  · rw [relativeCutPoint_zero U ax ι hι ind oracle hU hA h0 hDiag] at h
    exact (nonbounded_ex_not_at_zero hb h).elim
  · exact literalCutSat_nonbounded_exists U ax ι hι ind oracle hU hA h0 hDiag a p e hp hb h

end TruthLib.RigidityArithmeticUpper.SatBlock
