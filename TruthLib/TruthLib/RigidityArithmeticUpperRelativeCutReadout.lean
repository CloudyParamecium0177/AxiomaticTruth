import TruthLib.RigidityArithmeticUpperRelativeAtomic
import TruthLib.RigidityArithmeticUpperCutLanguage

/-! The source-definable relative coded readout agrees with the
ordinary semantics of the actual interpreted quotient on each
externally given formula and correctly coded representative assignment. -/
namespace TruthLib.RigidityArithmeticUpper.RelativeHenkin
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable] [L.Eq]
variable (T : Theory L) [T.Δ₁] [𝗘𝗤 L ⪯ T]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hT : ∀ q ∈ T.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))

local notation "Hₕ" => RelativeHenkinSet T ι hι ind oracle
local notation "Domₕ" => RelativeDomain T ι hι ind oracle
local notation "Nₕ" => relativeModelStructure T ι hι ind oracle hT hA h0
local notation "Satₕ" => RelativeHenkinSatisfies T ι hι ind oracle
local notation "evalTermₕ" => relativeValuation T ι hι ind oracle hT hA h0

include hT hA h0 in
/-- Literal ground atoms are evaluated at their unique term values in the
actual relative model, even for arbitrary internally coded terms. -/
theorem relative_ground_relation {k : ℕ} (R : L.Rel k) (v : Fin k → Term M L) :
    Hₕ (Bootstrapping.Semiformula.rel R v : Formula M L).val ↔
      @Tarski.Structure.rel L Domₕ Nₕ k R (relativeTermValue T ι hι ind oracle hT hA h0 ∘ v) := by
  exact relative_rel_iff T ι hι ind oracle hT hA h0 R
    (fun i => relativeTermValue_spec T ι hι ind oracle hT hA h0 (v i))

include hT hA h0 in
theorem relative_ground_function {k : ℕ} (F : L.Func k) (v : Fin k → Term M L) :
    relativeTermValue T ι hι ind oracle hT hA h0 (Bootstrapping.Semiterm.func F v) =
      @Tarski.Structure.func L Domₕ Nₕ k F (relativeTermValue T ι hι ind oracle hT hA h0 ∘ v) := by
  apply (relativeTermValue_eq_iff T ι hι ind oracle hT hA h0).mpr
  exact relative_equal_func T ι hι ind oracle hT hA h0 F
    (fun i => relativeTermValue_spec T ι hι ind oracle hT hA h0 (v i))

end TruthLib.RigidityArithmeticUpper.RelativeHenkin

namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

instance : L.Eq where eq := Sum.inl Language.Eq.eq

def cutOrder : L.Rel 2 := Sum.inl Language.LT.lt

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (T : Theory L) [T.Δ₁] [𝗘𝗤 L ⪯ T]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hT : ∀ q ∈ T.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))

noncomputable def cutNumeral (a : M) : Term M L := ⟨numeral a, numeral_wellFormed a⟩

noncomputable def cutName : Term M L := ⟨cutoffTerm, cutoff_wellFormed⟩

local notation "Domₕ" => RelativeDomain T ι hι ind oracle
local notation "Nₕ" => relativeModelStructure T ι hι ind oracle hT hA h0
local notation "valₕ" => relativeTermValue T ι hι ind oracle hT hA h0

theorem aboveOld_literal (a : M) :
    (Bootstrapping.Semiformula.rel cutOrder ![cutNumeral a,cutName] : Formula M L).val = aboveOld a := by
  rw [Bootstrapping.Semiformula.rel_val,quote_rel_def]
  simp [aboveOld,cutOrder,cutNumeral,cutName]
  rfl

include hT hA h0 in
/-- If the corresponding literal extra axioms belong to the oracle, the
actual interpretation of the new constant exceeds every old numeral point. -/
theorem relative_cutoff_above
    (hAbove : ∀ a : M, oracle.Evalb ![aboveOld a]) (a : M) :
    @Tarski.Structure.rel L Domₕ Nₕ 2 cutOrder ![valₕ (cutNumeral a), valₕ cutName] := by
  have h := relativeHenkinSet_oracle_axiom T ι hι ind oracle hT hA h0 (hAbove a)
  rw [← aboveOld_literal] at h
  have hm := (relative_ground_relation T ι hι ind oracle hT hA h0
    cutOrder ![cutNumeral a,cutName]).mp h
  have eqVec : (valₕ ∘ ![cutNumeral a,cutName]) = ![valₕ (cutNumeral a), valₕ cutName] := by
    apply funext
    simp [Fin.forall_fin_succ]
  rwa [eqVec] at hm

include hT hA h0 in
/-- A genuinely new point, for the actual new language constant. Only the
literal old irreflexivity instances are required here. -/
theorem relative_cutoff_not_old
    (hAbove : ∀ a : M, oracle.Evalb ![aboveOld a])
    (hIrrefl : ∀ a : M, oracle.Evalb
      ![(∼(Bootstrapping.Semiformula.rel cutOrder ![cutNumeral a,cutNumeral a] : Formula M L)).val]) :
    ∀ a : M, valₕ cutName ≠ valₕ (cutNumeral a) := by
  intro a he
  let f : Formula M L := Bootstrapping.Semiformula.rel cutOrder ![cutNumeral a,cutNumeral a]
  have hr := relative_cutoff_above T ι hι ind oracle hT hA h0 hAbove a
  rw [he] at hr
  have heq : (valₕ ∘ ![cutNumeral a,cutNumeral a]) = ![valₕ (cutNumeral a),valₕ (cutNumeral a)] := by
    apply funext
    simp [Fin.forall_fin_succ]
  have hf : RelativeHenkinSet T ι hι ind oracle f.val :=
    (relative_ground_relation T ι hι ind oracle hT hA h0
      cutOrder ![cutNumeral a,cutNumeral a]).mpr (heq.symm ▸ hr)
  have hn := relativeHenkinSet_oracle_axiom T ι hι ind oracle hT hA h0 (hIrrefl a)
  exact (relativeHenkinSet_neg_iff T ι hι ind oracle hT hA h0 f.isSemiformula).mp hn hf

end TruthLib.RigidityArithmeticUpper.CutLanguage
