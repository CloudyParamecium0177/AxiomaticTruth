import TruthLib.RigidityArithmeticUpperCutTableQuote
import TruthLib.RigidityArithmeticUpperCutNumeration
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable (U : Theory L) [U.Δ₁] [𝗘𝗤 L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
local notation "Hh" => RelativeHenkinSet U ι hι ind oracle
local notation "Dh" => RelativeDomain U ι hι ind oracle

open SatBlock
local notation "Sh" => RelativeHenkinSatisfies U ι hι ind oracle

local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "vv" => cutInterpTermValue U ax ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle
set_option linter.style.haveILetI false
local notation "NN" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Rv" => relativeTermValue U ι hι ind oracle hU hA h0
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "tr" => cutTableTranslate
local notation "J" => fun c => cutFirstInterpretation (Tarski.Structure.lMap inclusion NN) (point c) (Lc c)

theorem mixed_EQ_code {p : M} (hp : p ∈ (𝗘𝗤 L).Δ₁Class) :
    ∃ φ ∈ 𝗘𝗤 L, p = (⌜φ⌝ : M) := by
  let l := (Theory.Eq.finite (L := L)).toFinset.toList
  have hh := Theory.Δ₁.sentential_subset (V := M) (𝗘𝗤 L)
    (Theory.Δ₁.ofFinite _ (Theory.Eq.finite (L := L))) hp
  obtain ⟨φ,hφ,he⟩ := (Derivation.mem_deltaClass_ofList_iff l p).mp hh
  exact ⟨φ,by simpa [l] using hφ,he⟩

include ax hU hA h0 in
theorem mixed_EQ_leaf (a : M) {p : M} (hp : p ∈ (𝗘𝗤 L).Δ₁Class) :
    Hh (tr a p) := by
  obtain ⟨φ,hφ,rfl⟩ := mixed_EQ_code hp
  apply (mixed_quoted_sentence U ax ι hι ind oracle hU hA h0 a φ).mpr
  letI : Nonempty Dh := ⟨point a⟩
  letI : Tarski.Structure L Dh := (J) a
  letI : Tarski.Structure.Eq L Dh := ⟨fun x y =>
    @Tarski.Structure.Eq.eq L Dh NN _ (relativeModelStructure_eq U ι hι ind oracle hU hA h0) x y⟩
  have h : Dh↓[L] ⊧* 𝗘𝗤 L := inferInstance
  exact models_iff.mp (models_theory_iff.mp h _ hφ)

include ax hU hA h0 in
theorem mixed_base_leaf (a : M) (T : ArithmeticTheory) [T.Δ₁]
    (hT : ∀ p ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence p)
    (ht : ∀ p ∈ T.Δ₁Class (V := M), p ∈ U.Δ₁Class)
    {p : M} (hp : p ∈ (cutBase T).Δ₁Class) :
    Hh (tr a p) := by
  change p ∈ (cutLift T ∪ 𝗘𝗤 L).Δ₁Class at hp
  rcases Theory.Δ₁Class.mem_union.mp hp with hp|hp
  · have hb := ((cutLift_mem_iff T).mp hp).1
    apply (cutTable_old_readout U ax ι hι ind oracle hU hA h0 a (hT _ hb).1).mpr
    have hf := (hU p (ht _ hb)).1
    apply relativeHenkinSet_of_derivable U ι hι ind oracle hU hA h0 (s := (∅ : M)) hf (by simp)
    exact relativeDerivable_of_native U (Derivable.by_axm (by simp [hf]) p (by simp) (ht _ hb))
  · exact mixed_EQ_leaf U ax ι hι ind oracle hU hA h0 a hp

variable (hd : ArithmeticDiagramAccepted (M := M) oracle)

include ax hU hA h0 hd in
theorem mixed_CS_leaf (a : M) {p : M} (hp : cutoffCSLeafAxiom p) :
    Hh (tr a p) := by
  obtain ⟨φ,hφ,rfl⟩ := hp
  apply (mixed_quoted_sentence U ax ι hι ind oracle hU hA h0 a φ).mpr
  letI := Ar
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  exact firstStage_models_CSLeafCodes U ax ι hι ind oracle hU hA h0 hd a φ hφ

/-- A member of the elementary diagram uses a standard arithmetic formula
and arbitrary source numerals. No claim of internal enumerability. -/
def elementaryLeaf (p : M) : Prop :=
  ∃ (n : ℕ) (φ : ArithmeticSemisentence n) (v : Fin n → M),
    (M ⊧/v φ) ∧ p = (((⌜φ⌝ : Bootstrapping.Semiformula M ℒₒᵣ n).subst
      (fun i => (𝕹 (v i) : Term M ℒₒᵣ))).val)

include ax hU hA h0 hd in
omit [𝗘𝗤 L ⪯ U] in
theorem mixed_elementary_leaf (a : M) {p : M} (hp : elementaryLeaf p) :
    Hh (tr a p) := by
  obtain ⟨n,φ,v,hv,rfl⟩ := hp
  apply (cutTable_old_readout U ax ι hι ind oracle hU hA h0 a
    (Semiformula.isSemiformula_zero _)).mpr
  exact relativeHenkinSet_oracle_axiom U ι hι ind oracle hU hA h0 (hd _ φ v hv)

include ax hU hA h0 in
omit [𝗘𝗤 L ⪯ U] in
theorem mixed_old_leaf (a : M) {scope : M → Prop} {S : M → M → Prop}
    (old : ∀ p, oldDiagram (L := ℒₒᵣ) scope S p → oracle.Evalb ![p])
    {p : M} (hp : oldDiagram (L := ℒₒᵣ) scope S p) : Hh (tr a p) :=
  (cutTable_old_readout U ax ι hι ind oracle hU hA h0 a hp.1.1).mpr
    (relativeHenkinSet_oracle_axiom U ι hι ind oracle hU hA h0 (old _ hp))

end TruthLib.RigidityArithmeticUpper.CutLanguage

