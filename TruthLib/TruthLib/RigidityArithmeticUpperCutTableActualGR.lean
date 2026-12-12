import TruthLib.RigidityArithmeticUpperCutTableGuardReadout
import TruthLib.RigidityArithmeticUpperCutTableFinite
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
variable (hd : ArithmeticDiagramAccepted (M := M) oracle)
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hd
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600

open InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]
variable (hPA : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
  ∀ p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class (V := V), p ∈ T.Δ₁Class)

include ax hU hA h0 hd hPA in
theorem firstStage_models_GR (a : M)
    (hRFN : uniformReflectionCode T 2 (guardedSat (satUnary a)).val ∈ U.Δ₁Class) :
    letI := Ar
    letI := Pm
    @FirstOrder.Semiformula.Evalb L Dh 0
      (cutFirstInterpretation inferInstance (point a) (Lc a)) ![] (cutoffGR T) := by
  letI := Ar
  letI := Pm
  letI : Tarski.Structure L Dh := cutFirstInterpretation inferInstance (point a) (Lc a)
  apply (cutoffGR_readout T (cutFirstInterpretation_lMap _ (point a) (Lc a))).mpr
  rintro p ⟨hp,hr⟩ ⟨f,hPr,hf⟩
  change SigmaPullback (point a) 0 p at hr
  change ∀ q ∈ f, (ℒₒᵣ).IsSentence q ∧ Lc a q 0 at hf
  change Lc a p 0
  have hs : ∀ q ∈ f, (ℒₒᵣ).IsSentence q ∧ SigmaPullback (point a) 0 q := by
    intro q hq
    have he := ((relative_satA_actual U ax ι hι ind oracle hU hA h0 hd a q (0:Dh)).mp (hf q hq).2).1
    exact ⟨(hf q hq).1, by simpa using he⟩
  have hG := guardedSat_proof_of_scope T (hPA Dh) hp hr hs hPr
  have hR := relative_nativeRFN_two U ax ι hι ind oracle hU hA h0 hd T
    (guardedSat (satUnary a)) hRFN f p
  rw [guardedSat_point U ax ι hι ind oracle hU hA h0 hd a,
    guardedSat_readout U ax ι hι ind oracle hU hA h0 hd a f p] at hR
  exact hR hG (fun q hq => (hf q hq).2)

include ax hU hA h0 hd hPA in
theorem mixed_GR_leaf (a : M)
    (hRFN : uniformReflectionCode T 2 (guardedSat (satUnary a)).val ∈ U.Δ₁Class)
    {p : M} (hp : cutoffGRAxiom T p) : Hh (tr a p) := by
  obtain rfl : p = (⌜cutoffGR T⌝ : M) := hp
  apply (mixed_quoted_sentence U ax ι hι ind oracle hU hA h0 a (cutoffGR T)).mpr
  letI := Ar
  rw [←relativeCutORing_structure U ι hι ind oracle hU hA h0]
  exact firstStage_models_GR U ax ι hι ind oracle hU hA h0 hd T hPA a hRFN

end TruthLib.RigidityArithmeticUpper.CutLanguage
