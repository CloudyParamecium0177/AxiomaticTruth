import TruthLib.RigidityArithmeticUpperSatRunCloseTerms
import TruthLib.RigiditySatClosedTermState

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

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
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
set_option linter.style.haveILetI false

/-- Effective satisfaction of the literal code at quotient p,e. -/
local notation "Lc" => literalCutSat U ι hι ind oracle

include ax hDiag in
/-- The same literal Sat stage reads a target assignment and its literal
native closed instance identically, for every internal formula. -/
theorem literalCutSat_close_terms (a : M) (p e : D) :
    letI := Ar
    letI := Pm
    ClosedTerms e → IsSemiformula ℒₒᵣ (len e) p →
      (Lc a p (termValVec 0 (len e) e) ↔ Lc a (subst ℒₒᵣ e p) (0 : D)) := by
  letI := Ar
  letI := Pm
  intro hc hp
  have hcomp : closeTermsState 0 e (compile (len e) p) = compile 0 (subst ℒₒᵣ e p) := by
    simpa [closeMatrixTerms,retainClosedVec] using compile_closeMatrixTerms_state (k:=0) (e:=e) (p:=p) hc (by simpa using hp)
  have hview := (compile_stateView hp).1
  have hty : IsSemiformula ℒₒᵣ
      (len (π₁ (π₁ (compile (len e) p))) + len e)
      (π₂ (π₁ (compile (len e) p))) := by
    simpa only [add_comm] using hview.2.2
  have hr := (literalSat_run_close_terms U ax ι hι ind oracle hU hA h0 hDiag a
      (π₁ (π₁ (compile (len e) p))) e (π₂ (π₁ (compile (len e) p))) hc hty hview.2.1).1
  unfold literalCutSat
  rw [relative_satA_actual U ax ι hι ind oracle hU hA h0 hDiag,
    relative_satA_actual U ax ι hι ind oracle hU hA h0 hDiag]
  simp only [show len (0 : D) = 0 by simp, len_termValVec hc.isUTerm]
  have hk : IsSemiformula ℒₒᵣ 0 (subst ℒₒᵣ e p) := hp.subst hc
  rw [←hcomp]
  refine and_congr ?_ ?_
  · simp [SigmaPullback,hp,hk,←hcomp,closeTermsState,closeTermsCandidate]
  · simpa [closeTermsState,closeTermsCandidate] using hr

include ax hDiag in
/-- Equal values of arbitrary internal closed term lists give the same truth at
the exact same literal Sat stage, without reflection in the target. -/
theorem literalCutSat_simultaneous_regular (a : M) (p e w : D) :
    letI := Ar
    letI := Pm
    ClosedTerms e → ClosedTerms w → IsSemiformula ℒₒᵣ (len e) p →
    len w = len e → (∀ i : D, @LT.lt D (Ar).toLT i (len e) → termVal 0 e.[i] = termVal 0 w.[i]) →
    (Lc a (subst ℒₒᵣ e p) (0 : D) ↔ Lc a (subst ℒₒᵣ w p) (0 : D)) := by
  letI := Ar
  letI := Pm
  intro he hw hp hlen hval
  have evalEq : termValVec 0 (len e) e = termValVec 0 (len w) w := by
    apply nth_ext' (len e) (len_termValVec he.isUTerm) ((len_termValVec hw.isUTerm).trans hlen)
    intro i hi
    rw [nth_termValVec he.isUTerm hi,nth_termValVec hw.isUTerm (hlen.symm ▸ hi)]
    exact hval i hi
  have h₁ := literalCutSat_close_terms U ax ι hι ind oracle hU hA h0 hDiag a p e he hp
  have h₂ := literalCutSat_close_terms U ax ι hι ind oracle hU hA h0 hDiag a p w hw (hlen.symm ▸ hp)
  exact h₁.symm.trans (evalEq ▸ h₂)

#print axioms literalCutSat_close_terms
#print axioms literalCutSat_simultaneous_regular
end TruthLib.RigidityArithmeticUpper.SatBlock
