import TruthLib.RigidityArithmeticUpperSatFixedOracleTerms

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

/-- External finite first-order syntax with arithmetic terms and one binary
truth atom. The arity includes parameter slots. -/
inductive FixedSatSyntax : ℕ → Type
  | arithmetic {n} : ArithmeticSemisentence n → FixedSatSyntax n
  | sat {n} : ClosedSemiterm ℒₒᵣ n → ClosedSemiterm ℒₒᵣ n → FixedSatSyntax n
  | neg {n} : FixedSatSyntax n → FixedSatSyntax n
  | and {n} : FixedSatSyntax n → FixedSatSyntax n → FixedSatSyntax n
  | or {n} : FixedSatSyntax n → FixedSatSyntax n → FixedSatSyntax n
  | all {n} : FixedSatSyntax (n+1) → FixedSatSyntax n
  | exs {n} : FixedSatSyntax (n+1) → FixedSatSyntax n

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def FixedSatSyntax.code (a : M) : {n : ℕ} → FixedSatSyntax n → M
  | _, .arithmetic φ => ⌜φ⌝
  | n, .sat t u => ((satSemiformula a).subst
      (![⌜t⌝,⌜u⌝] : Bootstrapping.SemitermVec M ℒₒᵣ 2 n)).val
  | _, .neg φ => Bootstrapping.neg ℒₒᵣ (φ.code a)
  | _, .and φ ψ => φ.code a ^⋏ ψ.code a
  | _, .or φ ψ => φ.code a ^⋎ ψ.code a
  | _, .all φ => ^∀ (φ.code a)
  | _, .exs φ => ^∃ (φ.code a)

theorem FixedSatSyntax.closed (a : M) {n : ℕ} (φ : FixedSatSyntax n) :
    (ℒₒᵣ).IsSemisentence (n:M) (φ.code a) := by
  induction φ with
  | arithmetic φ => exact Language.IsSemisentence.quote φ
  | sat t u =>
    have hs : (ℒₒᵣ).IsSemisentence ((2:ℕ):M) (satSemiformula a).val := by
      simpa only [Nat.cast_ofNat,satSemiformula_val] using satCode_closed a
    rename_i n
    have h := relative_subst_termVec_closed (satSemiformula a) hs ![t,u]
    have he : (fun i => (⌜(![t,u] i)⌝ : Bootstrapping.Semiterm M ℒₒᵣ n)) = ![⌜t⌝,⌜u⌝] := by
      apply funext; simp [Fin.forall_fin_succ]
    simpa only [he,FixedSatSyntax.code] using h
  | neg _ ih => exact Language.IsSemisentence.neg_iff.mpr ih
  | and _ _ ih₁ ih₂ => exact Language.IsSemisentence.and_iff.mpr ⟨ih₁,ih₂⟩
  | or _ _ ih₁ ih₂ => exact Language.IsSemisentence.or_iff.mpr ⟨ih₁,ih₂⟩
  | all _ ih => exact Language.IsSemisentence.all_iff.mpr (by simpa only [Nat.cast_succ] using ih)
  | exs _ ih => exact Language.IsSemisentence.exs_iff.mpr (by simpa only [Nat.cast_succ] using ih)

variable {D' : Type*} [Tarski.Structure ℒₒᵣ D']
def FixedSatSyntax.eval (Q : D' → D' → Prop) : {n : ℕ} → FixedSatSyntax n → (Fin n → D') → Prop
  | _, .arithmetic φ, e => φ.Eval e Empty.elim
  | _, .sat t u, e => Q (t.val e Empty.elim) (u.val e Empty.elim)
  | _, .neg φ, e => ¬ φ.eval Q e
  | _, .and φ ψ, e => φ.eval Q e ∧ ψ.eval Q e
  | _, .or φ ψ, e => φ.eval Q e ∨ ψ.eval Q e
  | _, .all φ, e => ∀ x, φ.eval Q (x :> e)
  | _, .exs φ, e => ∃ x, φ.eval Q (x :> e)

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


local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle

include ax hU hA h0 in
theorem FixedSatSyntax.readout (a : M) {n : ℕ} (φ : FixedSatSyntax n) (e : Fin n → D) :
    S (φ.code a) (n:M) (packNames n (fun i => (e i).val)) ↔
      @FixedSatSyntax.eval D ((N).lMap inclusion) (Lc a) n φ e := by
  induction φ with
  | arithmetic φ =>
    exact relative_packed_old_quote U ι hι ind oracle hU hA h0 φ e
  | sat t u =>
    rename_i n
    have hs := relative_subst_termVec_readout U ax ι hι ind oracle hU hA h0
      (satSemiformula a) ![t,u] e
    have hc : (fun i => (⌜(![t,u] i)⌝ : Bootstrapping.Semiterm M ℒₒᵣ n)) = ![⌜t⌝,⌜u⌝] := by
      apply funext; simp [Fin.forall_fin_succ]
    let ev := FirstOrder.Semiterm.val (s := (N).lMap inclusion) e Empty.elim
    have hv : (fun i : Fin 2 => (ev (![t,u] i)).val) = ![(ev t).val,(ev u).val] := by
      apply funext; simp [Fin.forall_fin_succ]
    rw [hc,hv] at hs
    simpa only [FixedSatSyntax.code,FixedSatSyntax.eval,literalCutSat,satSemiformula_val,
      show ((2:ℕ):M) = 2 by norm_num,ev] using hs
  | neg φ ih =>
    have hp := (φ.closed (M:=M) a).isSemiformula
    rw [FixedSatSyntax.code,←old_formula_neg hp,relativeHenkinSatisfies_neg_iff U ι hι ind oracle hU hA h0
      (old_semiformula hp)]
    exact not_congr (ih e)
  | and φ ψ ih₁ ih₂ =>
    rw [FixedSatSyntax.code,relativeHenkinSatisfies_and_iff U ι hι ind oracle hU hA h0
      (old_semiformula (φ.closed (M:=M) a).isSemiformula)
      (old_semiformula (ψ.closed (M:=M) a).isSemiformula)]
    exact and_congr (ih₁ e) (ih₂ e)
  | or φ ψ ih₁ ih₂ =>
    rw [FixedSatSyntax.code,relativeHenkinSatisfies_or_iff U ι hι ind oracle hU hA h0
      (old_semiformula (φ.closed (M:=M) a).isSemiformula)
      (old_semiformula (ψ.closed (M:=M) a).isSemiformula)]
    exact or_congr (ih₁ e) (ih₂ e)
  | all φ ih =>
    have hp := old_semiformula (φ.closed (M:=M) a).isSemiformula
    rw [FixedSatSyntax.code,relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0
      symbolsStandard (by simpa only [Nat.cast_succ] using hp)]
    apply forall_congr'
    intro x
    simpa only [Nat.cast_succ,packNames,Matrix.vecTail,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Function.comp_def] using ih (x :> e)
  | exs φ ih =>
    have hp := old_semiformula (φ.closed (M:=M) a).isSemiformula
    rw [FixedSatSyntax.code,relative_satisfies_exists_on_domain U ι hι ind oracle hU hA h0
      symbolsStandard (by simpa only [Nat.cast_succ] using hp)]
    apply exists_congr
    intro x
    simpa only [Nat.cast_succ,packNames,Matrix.vecTail,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Function.comp_def] using ih (x :> e)

include ax hU hA h0 in
theorem fixedSat_parameterFree_induction (a : M) (φ : FixedSatSyntax 1) :
    let A : D → Prop := fun x => @FixedSatSyntax.eval D ((N).lMap inclusion) (Lc a) 1 φ ![x]
    letI := Ar
    A 0 → (∀ x, A x → A (x+1)) → ∀ x, A x := by
  dsimp only
  letI := Ar
  intro hz hs x
  have hr (x : D) : S (φ.code a) 1 (ppair x.val 0) ↔
      @FixedSatSyntax.eval D ((N).lMap inclusion) (Lc a) 1 φ ![x] := by
    simpa [packNames,Nat.cast_one] using φ.readout U ax ι hι ind oracle hU hA h0 a ![x]
  exact (hr x).mp (relative_target_induction U ax ι hι ind oracle hU hA h0
    (by simpa only [Nat.cast_one] using φ.closed (M:=M) a) ((hr 0).mpr hz)
    (fun i hi => (hr (i+1)).mpr (hs i ((hr i).mp hi))) x)

#print axioms FixedSatSyntax.closed
#print axioms FixedSatSyntax.readout
#print axioms fixedSat_parameterFree_induction
end TruthLib.RigidityArithmeticUpper.SatBlock
