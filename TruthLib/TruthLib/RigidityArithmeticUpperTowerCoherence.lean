import TruthLib.RigidityArithmeticUpperTowerSubstitution
import TruthLib.RigidityArithmeticUpperSatOracleQuery
import TruthLib.RigidityArithmeticUpperSatAssignmentCloseAll
import TruthLib.RigidityArithmeticUpperSatProofReadSentences

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open RelativeHenkin CutLanguage
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The old truth assignment only has to read its own literal closures
and separate a sentence from its negation in their common scope. -/
structure Reads (c : M) (S : M → M → Prop) : Prop where
  close : ∀ p e, (ℒₒᵣ).IsSemisentence (len e) p →
    (S p e ↔ S (closeByAssignment p e) 0)
  negate : ∀ p e, Ready c (len e) p → (S (neg ℒₒᵣ p) e ↔ ¬ S p e)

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

include ax hU hA h0 in
/-- Closed agreement comes from the actual PA proof of disquotation
at the inherited index a. The target cutoff here is not cutName. -/
theorem coherent_closed {c a p : M} {S : M → M → Prop}
    (src : Reads c S) (ha : c ≤ a)
    (acc : ∀ q, oldDiagram (L:=ℒₒᵣ) (SigmaPullback c 0) S q → oracle.Evalb ![q])
    (hp : Ready c 0 p) :
    Lc a (point p) (point (0:M)) ↔ S p 0 := by
  let P : Bootstrapping.Formula M ℒₒᵣ := ⟨p,hp.1.isSemiformula⟩
  let Q : Bootstrapping.Formula M ℒₒᵣ :=
    ⟨sourceSatQuery a p 0,(sourceSatQuery_closed a p 0).isSemiformula⟩
  have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡘 Q :=
    tprovable_iff_provable.mpr (provable_sat_all_sentences hp.1 (hp.2.1.2.trans ha))
  apply sat_source_query_of_old_diagram U ax ι hι ind oracle hU hA h0 a p hp.1
    (SigmaPullback c 0) S acc hp.2.1 hp.2.2 (src.negate p 0 (by simpa using hp))
  · change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡒 Q
    cl_prover [h]
  · change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ Q 🡒 P
    cl_prover [h]

include ax hDiag hU hA h0 in
/-- Open agreement along the actual point map. Arithmetic elementarity
and initiality transport numeral vectors of arbitrary internal length. -/
theorem coherent_open {c a p e : M} {S : M → M → Prop}
    (src : Reads c S) (ha : c ≤ a)
    (acc : ∀ q, oldDiagram (L:=ℒₒᵣ) (SigmaPullback c 0) S q → oracle.Evalb ![q])
    (E : letI := Ar; M ⊆ₑ D)
    (he : letI := Ar; IsElementary (fun {_} _ => True) E.emb)
    (hpt : letI := Ar; ∀ x, E x = point x)
    (hp : Ready c (len e) p) : Lc a (point p) (point e) ↔ S p e := by
  let := Ar
  let := Pm
  have hp' := (map_semisentence E he _ _).mpr hp.1
  rw [map_len E he,hpt,hpt] at hp'
  have hh := coherent_closed U ax ι hι ind oracle hU hA h0 src ha acc hp.close
  have ht := map_close E he p e
  rw [hpt,hpt,hpt] at ht
  have hz : point (0:M) = (0:D) := by rw [←hpt]; simp
  rw [ht,hz] at hh
  exact (literalCutSat_close_all U ax ι hι ind oracle hU hA h0 hDiag a _ _ hp'.isSemiformula).trans
    (hh.trans (src.close p e hp.1).symm)

end TruthLib.RigidityArithmeticUpper.Tower
