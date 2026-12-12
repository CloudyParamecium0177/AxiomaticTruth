import TruthLib.RigidityArithmeticUpperCutTableLiteralStage

/-! Conversion from literal leaves to the next relative stage. The new
reader's bound is an embedded old point, not the fresh Cut constant. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 1200000
set_option maxRecDepth 1700
set_option linter.style.haveILetI false

theorem endEmbedding_big {D : Type} [ORingStructure D] [D↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (F : M ⊆ₑ D) {a : M} (ha : ∀ k : ℕ, (k:M) ≤ a) :
    ∀ k : ℕ, (k:D) ≤ F a := by
  intro k
  rw [← F.emb_natCast k]
  rcases lt_or_eq_of_le (ha k) with h|h
  · exact (F.emb_lt_emb.mpr h).le
  · exact le_of_eq (congrArg F h)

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
variable (hd : ArithmeticDiagramAccepted (M:=M) oracle)

local notation "Dh" => RelativeDomain U ι hι ind oracle
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hd
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle
local notation "Rv" => relativeTermValue U ι hι ind oracle hU hA h0

include ax hU hA h0 hd in
theorem literalTarget_stage (n : ℕ) (a : M)
    (hbig : ∀ k : ℕ, (k:M) ≤ a)
    (hRFN : uniformReflectionCode (compactStage n) 2 (guardedSat (satUnary a)).val ∈ U.Δ₁Class)
    (F : letI := Ar; M ⊆ₑ Dh) (hF : letI := Ar; ∀ x, F x = point x) :
    letI := Ar
    letI := Pm
    LiteralStage n (point a) (Lc a) := by
  letI := Ar
  letI := Pm
  letI : 𝗜𝚺₁ ⪯ compactStage n := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance
    (WeakerThan.ofSubset (compactStage_containsPA n))
  apply literalStage_of_leaf n
  · rw [← hF a]
    exact endEmbedding_big F hbig
  · exact firstStage_models_CSLeafCodes U ax ι hι ind oracle hU hA h0 hd a
  · intro p e h
    exact ((relative_satA_actual U ax ι hι ind oracle hU hA h0 hd a p e).mp h).1
  · exact literalCutSat_expanded_induction U ax ι hι ind oracle hU hA h0 a
  · exact firstStage_models_GR U ax ι hι ind oracle hU hA h0 hd (compactStage n)
      (fun _ _ _ => compactStage_includes_PA n) a hRFN

include hU hA h0 in
theorem literalTarget_fresh (habove : ∀ x : M, oracle.Evalb ![aboveOld x]) (x : M) :
    @LT.lt Dh (Ar).toLT (point x) (Rv cutName) :=
  relative_cutoff_above U ι hι ind oracle hU hA h0 habove x

end TruthLib.RigidityArithmeticUpper.CutLanguage
