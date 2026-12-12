import TruthLib.RigidityArithmeticUpperCutTableSuccessorOracle
import TruthLib.RigidityArithmeticUpperCutTableTarget

/-! A proper elementary end extension, with the canonical target
arithmetic and the literal next reader. We keep the new value of
cutName separate from the inherited reader bound. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 1600000
set_option maxRecDepth 2000
set_option linter.style.haveILetI false

variable {c : M} {S : M → M → Prop} {n : ℕ}
variable (h : LiteralStage (n+2) c S)
local notation "U" => literalSuccessorBase n
local notation "ax" => literalSuccessor_PA (M:=M) n
local notation "inc" => fixedSatInclusion
local notation "red" => fixedSatStructure_reduct S
local notation "O" => literalSuccessorOracle n
local notation "hU" => literalSuccessor_sentential (M:=M) n
local notation "hA" => literalSuccessor_sentences n S
local notation "h0" => literalSuccessor_consistent h
local notation "hd" => literalSuccessor_diagram h
local notation "Ar" => relativeCutORing U inc red h.ind O hU hA h0
local notation "Pm" => relativeCutPA U ax inc red h.ind O hU hA h0 hd
local notation "point" => relativeCutPoint U inc red h.ind O hU hA h0
local notation "Lc" => literalCutSat U inc red h.ind O
local notation "Rv" => relativeTermValue U inc red h.ind O hU hA h0
local notation "F" => relativeCutEndEmbedding U ax inc red h.ind O hU hA h0 hd
  (SigmaPullback c 0) S (literalStage_PA_GR h) (literalSuccessor_accepts h) (oldCutPredecessors_scope c)

theorem literalStage_step (a : M) (ha : c ≤ a) :
    letI := fixedSatStructure S
    letI := fixedSatStructure_oring S
    letI := Ar
    letI := Pm
    IsElementary (fun {_} _ => True) (F).emb ∧
      (∀ x : M, F x = point x) ∧
      (¬ Function.Surjective F) ∧
      (∀ x : M, @LT.lt _ (Ar).toLT (F x) (Rv cutName)) ∧
      LiteralStage n (F a) (Lc a) := by
  letI := fixedSatStructure S
  letI := fixedSatStructure_oring S
  letI := Ar
  letI := Pm
  refine ⟨?_,fun _ => rfl,?_,?_,?_⟩
  · exact relativeCutEndEmbedding_elementary U ax inc red h.ind O hU hA h0 hd
      (SigmaPullback c 0) S (literalStage_PA_GR h) (literalSuccessor_accepts h) (oldCutPredecessors_scope c)
  · exact relativeCutEndEmbedding_proper U ax inc red h.ind O hU hA h0 hd (SigmaPullback c 0) S
      (literalStage_PA_GR h) (literalSuccessor_accepts h) (oldCutPredecessors_scope c)
      (literalSuccessor_above n S)
  · exact literalTarget_fresh U inc red h.ind O hU hA h0 (literalSuccessor_above n S)
  · exact literalTarget_stage U ax inc red h.ind O hU hA h0 hd n a
      (fun k => (h.big k).trans ha) (literalSuccessor_accepted_RFN n a) F (fun _ => rfl)

include h in
/-- A packaging lemma with no target-model parameters. Unlike the exact
step above it intentionally hides the representative subtype. -/
theorem literalStage_step_exists [Countable M] (a : M) (ha : c ≤ a) :
    ∃ (D : Type) (A : ORingStructure D),
      letI := A
      ∃ (_hpa : D↓[ℒₒᵣ] ⊧* 𝗣𝗔) (_ : Countable D) (E : M ⊆ₑ D)
        (fresh : D) (Q : D → D → Prop),
        letI := _hpa
        IsElementary (fun {_} _ => True) E.emb ∧ ¬ Function.Surjective E ∧
          (∀ x, E x < fresh) ∧ LiteralStage n (E a) Q := by
  letI := fixedSatStructure S
  letI := fixedSatStructure_oring S
  letI := Ar
  letI := Pm
  obtain ⟨hel,_,hproper,hfresh,ht⟩ := literalStage_step h a ha
  exact ⟨RelativeDomain U inc red h.ind O,Ar,Pm,inferInstance,F,Rv cutName,Lc a,hel,hproper,hfresh,ht⟩

end TruthLib.RigidityArithmeticUpper.CutLanguage
