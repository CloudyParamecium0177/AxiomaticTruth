import TruthLib.RigidityArithmeticUpperSatNativeInductionAxiom
import TruthLib.RigidityArithmeticUpperRelativeOldCongruence

/-! Native Cut reader substitution by an old arithmetical term,
with actual interpreted target values. No old-code experiment
or assumption that every target value is an old numeral is used. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem quoted_old_closed_term {n : ℕ} (τ : ClosedSemiterm ℒₒᵣ n) :
    (⌜FirstOrder.Semiterm.lMap inclusion τ⌝ : M) = ⌜τ⌝ := by
  have h : FirstOrder.Semiterm.lMap inclusion (Rew.emb τ : SyntacticSemiterm ℒₒᵣ n) =
      (Rew.emb (FirstOrder.Semiterm.lMap inclusion τ) : SyntacticSemiterm CutLanguage.L n) := by
    induction τ with
    | bvar i => rfl
    | fvar x => exact x.elim
    | func f v ih => simp [FirstOrder.Semiterm.lMap,Function.comp_def,ih]
  change (⌜(Rew.emb (FirstOrder.Semiterm.lMap inclusion τ) :
      SyntacticSemiterm CutLanguage.L n)⌝ : M) =
    ⌜(Rew.emb τ : SyntacticSemiterm ℒₒᵣ n)⌝
  rw [←h]
  exact quoted_old_term (Rew.emb τ)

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
local notation "H" => RelativeHenkinSet U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "V" => relativeTermValue U ι hι ind oracle hU hA h0

include hU hA h0 in
theorem relative_old_subst_term_value {n : ℕ} (τ : ClosedSemiterm ℒₒᵣ n) (a : Fin n → D) :
    V (oldTermInto ((⌜τ⌝ : Bootstrapping.Semiterm M ℒₒᵣ n).subst
      (fun i => Bootstrapping.Semiterm.fvar (a i).val))) =
      FirstOrder.Semiterm.val (s := (N).lMap inclusion) a Empty.elim τ := by
  let s := packNames n (fun i => (a i).val)
  let τ' := FirstOrder.Semiterm.lMap inclusion τ
  have hw : IsSemiterm CutLanguage.L (n:M) (⌜τ'⌝ : M) := by simp [Semiterm.empty_quote_eq]
  have h := relative_quoted_term_readout U ι hι ind oracle hU hA h0 τ' s a
      (packNames_nth (fun i => (a i).val)) hw
  rw [show FirstOrder.Semiterm.val (s := N) a Empty.elim τ' =
    FirstOrder.Semiterm.val (s := (N).lMap inclusion) a Empty.elim τ from
      FirstOrder.Semiterm.val_lMap inclusion N a Empty.elim] at h
  have hc : termInstance hw s = oldTermInto ((⌜τ⌝ : Bootstrapping.Semiterm M ℒₒᵣ n).subst
      (fun i => Bootstrapping.Semiterm.fvar (a i).val)) := by
    apply Bootstrapping.Semiterm.ext
    change termSubst CutLanguage.L (henkinFvarVec (n:M) s) (⌜τ'⌝ : M) =
      termSubst ℒₒᵣ (matrixToVec (fun i => (^&(a i).val : M))) (⌜τ⌝ : M)
    have hx : IsSemiterm ℒₒᵣ (n:M) (⌜τ⌝ : M) := by simp [Semiterm.empty_quote_eq]
    rw [quoted_old_closed_term,old_term_subst _ hx]
    exact congrArg (fun u : M => termSubst ℒₒᵣ u (⌜τ⌝ : M)) (packNames_fvarVec _)
  unfold relativeValuation at h
  rwa [hc] at h

include ax hU hA h0 in
theorem relative_single_subst_term_readout {n : ℕ} (φ : Bootstrapping.Semiformula M ℒₒᵣ 1)
    (τ : ClosedSemiterm ℒₒᵣ n) (a : Fin n → D) :
    S (φ.subst ![(⌜τ⌝ : Bootstrapping.Semiterm M ℒₒᵣ n)]).val (n:M)
      (packNames n (fun i => (a i).val)) ↔
    S φ.val 1 (ppair (FirstOrder.Semiterm.val (s := (N).lMap inclusion) a Empty.elim τ).val 0) := by
  let t : Bootstrapping.Semiterm M ℒₒᵣ n := ⌜τ⌝
  let s := packNames n (fun i => (a i).val)
  let R : Bootstrapping.SemitermVec M ℒₒᵣ n 0 := fun i => Bootstrapping.Semiterm.fvar (a i).val
  let w : Term M ℒₒᵣ := t.subst R
  let z : D := V (oldTermInto w)
  let Z : Term M ℒₒᵣ := Bootstrapping.Semiterm.fvar z.val
  have he : z = FirstOrder.Semiterm.val (s := (N).lMap inclusion) a Empty.elim τ :=
    relative_old_subst_term_value U ι hι ind oracle hU hA h0 τ a
  rw [←he]
  change S (φ.subst ![t]).val (n:M) s ↔ S φ.val 1 (packNames 1 ![z.val])
  unfold RelativeHenkinSatisfies
  rw [old_subst (φ.subst ![t]).isSemiformula (isSemitermVec_henkinFvarVec ℒₒᵣ _ _),
    old_subst (by simpa only [Nat.cast_one] using φ.isSemiformula)
      (isSemitermVec_henkinFvarVec ℒₒᵣ _ _)]
  have hR : henkinFvarVec (n:M) s = matrixToVec (fun i => (R i).val) := packNames_fvarVec _
  have hZ : henkinFvarVec 1 (packNames 1 ![z.val]) = matrixToVec (fun i => (![Z] i).val) := by
    rw [show (1:M) = ((1:ℕ):M) from Nat.cast_one.symm,packNames_fvarVec]
    rfl
  rw [hR,hZ]
  change H ((φ.subst ![t]).subst R).val ↔ H (φ.subst ![Z]).val
  rw [Bootstrapping.Semiformula.substs_substs]
  change H (φ.subst ![w]).val ↔ H (φ.subst ![Z]).val
  apply relative_old_subst_congr U ax ι hι ind oracle hU hA h0
  intro i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  change H (Bootstrapping.Semiformula.equal (oldTermInto w) (Bootstrapping.Semiterm.fvar z.val)).val
  exact relativeTermValue_spec U ι hι ind oracle hU hA h0 (oldTermInto w)

end TruthLib.RigidityArithmeticUpper.SatBlock
