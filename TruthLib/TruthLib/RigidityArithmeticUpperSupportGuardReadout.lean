import TruthLib.RigidityArithmeticUpperSupportGuard
import TruthLib.RigidityArithmeticUpperSatTruthTable

namespace TruthLib.RigidityArithmeticUpper
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin SatBlock CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def supportGuardBody (P : Semiformula M ℒₒᵣ 1) : Semiformula M ℒₒᵣ 2 :=
  (⌜bitDef.val⌝ : Semiformula M ℒₒᵣ 2) 🡒 P.subst (fun _ => Bootstrapping.Semiterm.bvar 0)

noncomputable def supportGuardOpen (P : Semiformula M ℒₒᵣ 1) : Semiformula M ℒₒᵣ 1 :=
  ∀¹ supportGuardBody P

theorem supportGuardBody_closed (P : Semiformula M ℒₒᵣ 1)
    (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    (ℒₒᵣ).IsSemisentence (2:M) (supportGuardBody P).val := by
  have h := reindex_no_free_names P (by simpa only [Nat.cast_one] using hP)
    (fun _ : Fin 1 => (0 : Fin 2))
  exact Language.IsSemisentence.imp_iff.mpr
    ⟨Language.IsSemisentence.quote (V:=M) bitDef.val, by simpa only [Nat.cast_ofNat] using h⟩

theorem supportGuardOpen_closed (P : Semiformula M ℒₒᵣ 1)
    (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    (ℒₒᵣ).IsSemisentence (1:M) (supportGuardOpen P).val := by
  apply Language.IsSemisentence.all_iff.mpr
  simpa only [one_add_one_eq_two] using supportGuardBody_closed P hP

theorem supportGuardOpen_specialize (P : Semiformula M ℒₒᵣ 1) (f : M) :
    (supportGuardOpen P).subst ![𝕹 f] = supportGuard P f := by
  simp only [supportGuardOpen,supportGuardBody,supportGuard,Semiformula.substs_all,
    Semiformula.substs_imp,Semiformula.substs_substs]
  congr 2
  · congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      apply Bootstrapping.Semiterm.ext
      simp
  · have hh : (fun _ : Fin 1 => (Bootstrapping.Semiterm.bvar 0 : Semiterm M ℒₒᵣ 1)) =
        (fun i => Bootstrapping.Semiterm.bvar i) := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    change P.subst (fun _ : Fin 1 => (Bootstrapping.Semiterm.bvar (0 : Fin 2)).subst (SemitermVec.q ![𝕹 f])) = P
    rw [show (fun _ : Fin 1 => (Bootstrapping.Semiterm.bvar (0 : Fin 2)).subst (SemitermVec.q ![𝕹 f])) =
      (fun _ : Fin 1 => (Bootstrapping.Semiterm.bvar 0 : Semiterm M ℒₒᵣ 1)) by funext i; simp,hh]
    exact Semiformula.subst_eq_self _ P (fun _ => rfl)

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
variable (h0 : RelativeConsistent U (fun p : M => oracle.Evalb ![p]))
variable (hDiag : ArithmeticDiagramAccepted (M := M) oracle)
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle



include ax hU hA h0 hDiag in
theorem supportGuardOpen_readout (P : Semiformula M ℒₒᵣ 1)
    (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val) (f : D) :
    letI := Ar
    letI := Pm
    S (supportGuardOpen P).val 1 (ppair f.val 0) ↔
      ∀ i : D, i ∈ f → S P.val 1 (ppair i.val 0) := by
  letI := Ar
  letI := Pm
  let Q : Semiformula M ℒₒᵣ 2 := P.subst (fun _ => Bootstrapping.Semiterm.bvar 0)
  have hQ : (ℒₒᵣ).IsSemisentence (2:M) Q.val := by
    simpa only [Q,Nat.cast_ofNat] using reindex_no_free_names P
      (by simpa only [Nat.cast_one] using hP) (fun _ : Fin 1 => (0 : Fin 2))
  have h2 : IsSemiformula CutLanguage.L ((1:M)+1) (supportGuardBody P).val := by
    rw [one_add_one_eq_two]
    exact old_semiformula (supportGuardBody_closed P hP).isSemiformula
  change S (^∀ ((supportGuardBody P).val)) 1 (ppair f.val 0) ↔ _
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard h2]
  apply forall_congr'
  intro i
  have B := Language.IsSemisentence.quote (V := M) bitDef.val
  change S (imp ℒₒᵣ (⌜bitDef.val⌝ : M) Q.val) (1+1) (ppair i.val (ppair f.val 0)) ↔ _
  have hBF : IsSemiformula ℒₒᵣ (2:M) (⌜bitDef.val⌝ : M) := by simpa only [Nat.cast_ofNat] using B.isSemiformula
  rw [one_add_one_eq_two,relative_sat_old_imp U ι hι ind oracle hU hA h0 hBF hQ.isSemiformula]
  have eq : (fun j => (![i,f] j).val) = ![i.val,f.val] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => have hj : j = 0 := Subsingleton.elim _ _; subst j; rfl
  have hB := relative_packed_old_quote U ι hι ind oracle hU hA h0 bitDef.val ![i,f]
  change S (⌜bitDef.val⌝ : M) 2 (packNames 2 (fun j => (![i,f] j).val)) ↔ _ at hB
  rw [eq] at hB
  change S (⌜bitDef.val⌝ : M) 2 (ppair i.val (ppair f.val 0)) ↔ _ at hB
  have hRe := relative_bound_reindex U ι hι ind oracle P (fun _ : Fin 1 => (0 : Fin 2))
    ![i.val,f.val]
  have hE : (![i.val,f.val] : Fin 2 → M) ∘ (fun _ : Fin 1 => (0 : Fin 2)) = ![i.val] := by
    funext j
    simp
  rw [hE] at hRe
  rw [hB, show S Q.val 2 (ppair i.val (ppair f.val 0)) ↔ S P.val 1 (ppair i.val 0) by
    simp only [Nat.cast_ofNat,Nat.cast_one] at hRe
    change S Q.val 2 (ppair i.val (ppair f.val 0)) ↔ S P.val 1 (ppair i.val 0) at hRe
    exact hRe]
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  have hb : (D ⊧/![i,f] bitDef.val) ↔ i ∈ f := by
    exact bit_defined.iff (v := ![i,f])
  rw [hb]

end TruthLib.RigidityArithmeticUpper
