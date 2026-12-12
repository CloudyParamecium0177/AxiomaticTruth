import TruthLib.RigidityArithmeticUpperSatLiteralTruthTable

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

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
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0


local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "H" => RelativeHenkinSet U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "V" => relativeTermValue U ι hι ind oracle hU hA h0

include ax hU hA h0 in
/-- Native finite typed substitution into an arbitrary source-internal
formula; the target values are not assumed to be old numerals. -/
theorem relative_subst_termVec_readout {m n : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ m)
    (τ : Fin m → ClosedSemiterm ℒₒᵣ n) (e : Fin n → D) :
    S (P.subst (fun i => (⌜τ i⌝ : Bootstrapping.Semiterm M ℒₒᵣ n))).val (n:M)
      (packNames n (fun i => (e i).val)) ↔
      S P.val (m:M) (packNames m (fun i =>
        (FirstOrder.Semiterm.val (s := (N).lMap inclusion) e Empty.elim (τ i)).val)) := by
  let R : Bootstrapping.SemitermVec M ℒₒᵣ n 0 :=
    fun i => Bootstrapping.Semiterm.fvar (e i).val
  let t : Bootstrapping.SemitermVec M ℒₒᵣ m n := fun i => ⌜τ i⌝
  let w : Bootstrapping.SemitermVec M ℒₒᵣ m 0 := fun i => (t i).subst R
  let z (i : Fin m) : D := V (oldTermInto (w i))
  let Z : Bootstrapping.SemitermVec M ℒₒᵣ m 0 := fun i => Bootstrapping.Semiterm.fvar (z i).val
  have hv (i : Fin m) : z i =
      FirstOrder.Semiterm.val (s := (N).lMap inclusion) e Empty.elim (τ i) :=
    relative_old_subst_term_value U ι hι ind oracle hU hA h0 (τ i) e
  have he : (fun i => (FirstOrder.Semiterm.val (s := (N).lMap inclusion) e Empty.elim (τ i)).val) =
    (fun i => (z i).val) := by funext i; rw [hv]
  rw [he,relative_packed_native U ι hι ind oracle (P.subst t),
    relative_packed_native U ι hι ind oracle P]
  change H ((P.subst t).subst R).val ↔ H (P.subst Z).val
  rw [Bootstrapping.Semiformula.substs_substs]
  apply relative_old_subst_congr U ax ι hι ind oracle hU hA h0
  intro i
  change H (Bootstrapping.Semiformula.equal (oldTermInto (w i))
    (Bootstrapping.Semiterm.fvar (z i).val)).val
  exact relativeTermValue_spec U ι hι ind oracle hU hA h0 (oldTermInto (w i))

theorem relative_subst_termVec_closed {m n : ℕ} (P : Bootstrapping.Semiformula M ℒₒᵣ m)
    (hp : (ℒₒᵣ).IsSemisentence (m:M) P.val) (τ : Fin m → ClosedSemiterm ℒₒᵣ n) :
    (ℒₒᵣ).IsSemisentence (n:M) (P.subst (fun i => (⌜τ i⌝ : Bootstrapping.Semiterm M ℒₒᵣ n))).val := by
  apply subst_no_free_names P hp
  intro i
  generalize τ i = t
  induction t with
  | bvar j => simp
  | fvar j => exact j.elim
  | func f v ih =>
    simp only [Semiterm.empty_typed_quote_func,Bootstrapping.Semiterm.shift_func]
    congr 1
    funext i
    exact ih i

#print axioms relative_subst_termVec_readout
#print axioms relative_subst_termVec_closed
end TruthLib.RigidityArithmeticUpper.SatBlock
