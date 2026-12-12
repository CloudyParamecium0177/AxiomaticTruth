import TruthLib.RigidityArithmeticUpperSatNativeInductionTerm

/-! The actual target relative satisfaction satisfies PA's literal
induction axiom at arbitrary source-internal closed unary matrices.
This is target semantic induction, derived from the native PA axiom
rather than silently using the source arithmetic induction. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem quote_seed_arg :
    (⌜(‘0’ : ClosedSemiterm ℒₒᵣ 0)⌝ : M) = numeral 0 := by
  rw [Semiterm.empty_quote_eq]
  exact congrArg (fun t : Bootstrapping.Semiterm M ℒₒᵣ 0 => t.val)
    (Semiterm.empty_typed_quote_numeral_eq_numeral (V := M) (n := 0) 0)

theorem quote_step_arg :
    (⌜(‘#0 + 1’ : ClosedSemiterm ℒₒᵣ 1)⌝ : M) = qqAdd (^#0 : M) (numeral 1) := by
  change (⌜(‘#0 + !!(↑(1:ℕ) : ClosedSemiterm ℒₒᵣ 1)’ : ClosedSemiterm ℒₒᵣ 1)⌝ : M) = _
  rw [Semiterm.empty_quote_eq,Semiterm.empty_typed_quote_add]
  change qqAdd (⌜(#0 : ClosedSemiterm ℒₒᵣ 1)⌝ : M) (⌜(↑(1:ℕ) : ClosedSemiterm ℒₒᵣ 1)⌝ : M) = _
  have h := congrArg (fun t : Bootstrapping.Semiterm M ℒₒᵣ 1 => t.val)
    (Semiterm.empty_typed_quote_numeral_eq_numeral (V := M) (n := 1) 1)
  rw [show ((1:ℕ):M) = 1 from Nat.cast_one] at h
  change (⌜(↑(1:ℕ) : ClosedSemiterm ℒₒᵣ 1)⌝ : M) = numeral (1:M) at h
  rw [h,Semiterm.empty_quote_bvar]
  norm_num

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
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0

include hU hA h0 in
omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem relative_sat_old_imp {n p q : M} (hp : IsSemiformula ℒₒᵣ n p)
    (hq : IsSemiformula ℒₒᵣ n q) (s : M) :
    S (imp ℒₒᵣ p q) n s ↔ (S p n s → S q n s) := by
  rw [imp,←old_formula_neg hp,
    relativeHenkinSatisfies_or_iff U ι hι ind oracle hU hA h0 (old_semiformula hp).neg
      (old_semiformula hq),
    relativeHenkinSatisfies_neg_iff U ι hι ind oracle hU hA h0 (old_semiformula hp)]
  tauto

include ax hU hA h0 in
theorem relative_sat_seed {p : M} (hp : IsSemiformula ℒₒᵣ 1 p) :
    letI := Ar
    S (nativeIndSeed p) 0 0 ↔ S p 1 (ppair (0:D).val 0) := by
  letI := Ar
  let φ : Bootstrapping.Semiformula M ℒₒᵣ 1 := ⟨p,by simpa only [Nat.cast_one]⟩
  let τ : ClosedSemiterm ℒₒᵣ 0 := ‘0’
  have h := relative_single_subst_term_readout U ax ι hι ind oracle hU hA h0 φ τ (![] : Fin 0 → D)
  have hc : (φ.subst ![(⌜τ⌝ : Bootstrapping.Semiterm M ℒₒᵣ 0)]).val = nativeIndSeed p := by
    change substs1 ℒₒᵣ (⌜τ⌝ : M) p = substs1 ℒₒᵣ (numeral 0) p
    rw [quote_seed_arg]
  rw [hc,←relativeCutORing_structure U ι hι ind oracle hU hA h0] at h
  simpa [φ,τ,packNames] using h

include ax hU hA h0 in
theorem relative_sat_succ {p : M} (hp : IsSemiformula ℒₒᵣ 1 p) (x : D) :
    letI := Ar
    S (nativeIndStep p) 1 (ppair x.val 0) ↔ S p 1 (ppair (x+1).val 0) := by
  letI := Ar
  let φ : Bootstrapping.Semiformula M ℒₒᵣ 1 := ⟨p,by simpa only [Nat.cast_one]⟩
  let τ : ClosedSemiterm ℒₒᵣ 1 := ‘#0 + 1’
  have h := relative_single_subst_term_readout U ax ι hι ind oracle hU hA h0 φ τ (![x] : Fin 1 → D)
  have hc : (φ.subst ![(⌜τ⌝ : Bootstrapping.Semiterm M ℒₒᵣ 1)]).val = nativeIndStep p := by
    change substs1 ℒₒᵣ (⌜τ⌝ : M) p = substs1 ℒₒᵣ (qqAdd (^#0) (numeral 1)) p
    rw [quote_step_arg]
  rw [hc,←relativeCutORing_structure U ι hι ind oracle hU hA h0] at h
  simpa [φ,τ,packNames] using h

include ax hU hA h0 in
theorem relative_target_induction {p : M} (hp : (ℒₒᵣ).IsSemisentence 1 p) :
    letI := Ar
    S p 1 (ppair (0:D).val 0) →
      (∀ x : D, S p 1 (ppair x.val 0) → S p 1 (ppair (x+1).val 0)) →
      ∀ x : D, S p 1 (ppair x.val 0) := by
  letI := Ar
  intro hz hs
  have hc0 := (nativeIndSeed_closed hp).isSemiformula
  have hc1 := (nativeIndStep_closed hp).isSemiformula
  have hi : IsSemiformula ℒₒᵣ (1:M) (imp ℒₒᵣ p (nativeIndStep p)) := by
    exact IsSemiformula.imp.mpr ⟨hp.isSemiformula,hc1⟩
  have ht : IsSemiformula ℒₒᵣ (0:M) (^∀ p) := by simp [hp.isSemiformula]
  have hq : IsSemiformula ℒₒᵣ (0:M) (^∀ (imp ℒₒᵣ p (nativeIndStep p))) := by simp [hi]
  have hj : IsSemiformula ℒₒᵣ (0:M) (imp ℒₒᵣ (^∀ (imp ℒₒᵣ p (nativeIndStep p))) (^∀ p)) := by
    exact IsSemiformula.imp.mpr ⟨hq,ht⟩
  have h := relative_native_indBody_true U ax ι hι ind oracle hU hA h0 hp
  rw [nativeRelIndBody_eq,relative_sat_old_imp U ι hι ind oracle hU hA h0 hc0 hj,
    relative_sat_old_imp U ι hι ind oracle hU hA h0 hq ht] at h
  have h₀ := h ((relative_sat_seed U ax ι hι ind oracle hU hA h0 hp.isSemiformula).mpr hz)
  have h₁ : S (^∀ (imp ℒₒᵣ p (nativeIndStep p))) 0 0 := by
    have hI : IsSemiformula CutLanguage.L ((0:M)+1) (imp ℒₒᵣ p (nativeIndStep p)) := by
      simpa only [zero_add] using old_semiformula hi
    rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hI]
    intro x
    rw [zero_add,relative_sat_old_imp U ι hι ind oracle hU hA h0 hp.isSemiformula hc1,
      relative_sat_succ U ax ι hι ind oracle hU hA h0 hp.isSemiformula]
    exact hs x
  have hP : IsSemiformula CutLanguage.L ((0:M)+1) p := by simpa only [zero_add] using old_semiformula hp.isSemiformula
  simpa only [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hP,zero_add] using h₀ h₁

end TruthLib.RigidityArithmeticUpper.SatBlock
