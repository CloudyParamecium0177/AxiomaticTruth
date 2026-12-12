import TruthLib.RigidityArithmeticUpperSatMatrixTransport
import TruthLib.RigiditySatClosedTermAmbientCore

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.style.haveILetI false

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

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
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "Pm" => relativeCutPA U ax ι hι ind oracle hU hA h0 hDiag
local notation "Sr" => sigmaRun U ι hι ind oracle
local notation "Pr" => piRun U ι hι ind oracle


include ax hDiag in
/-- Removing the ambient assignment preserves both actual Sat readers
while the arbitrary internal block prefix is unchanged. -/
theorem literalSat_run_close_terms (a : M) (v e p : D) :
    letI := Ar
    letI := Pm
    ClosedTerms e → IsSemiformula ℒₒᵣ (len v+len e) p → IsBounded p →
    (Sr a v (termValVec 0 (len e) e) p ↔ Sr a v 0 (closeMatrixTerms (len v) e p)) ∧
    (Pr a v (termValVec 0 (len e) e) p ↔ Pr a v 0 (closeMatrixTerms (len v) e p)) := by
  letI := Ar
  letI := Pm
  intro hc hp hb
  apply run_transport_matrix U ax ι hι ind oracle hU hA h0 hDiag a
  intro u hu
  have h := closeMatrixTerms_eval hc hp hb hu
  have he : append u (0 : D) = u := by
    apply nth_ext' (len u) (by simp [append_len]) rfl
    intro i hi
    exact append_nth_new _ _ _ hi
  rw [he]
  exact h.symm

#print axioms literalSat_run_close_terms
end TruthLib.RigidityArithmeticUpper.SatBlock
