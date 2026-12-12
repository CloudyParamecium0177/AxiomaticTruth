import TruthLib.RigidityArithmeticUpperCutTableLiteralStage

/-! A single exact choice of base and oracle. The relative consistency
proof is obtained from scoped GR two levels above the next reader.
The old oracle reads only the positive arithmetic diagram. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 1000000
set_option maxRecDepth 1700
set_option linter.style.haveILetI false

noncomputable abbrev literalSuccessorBase (n : ℕ) : Theory L :=
  cutBase (compactStage (n+1))

noncomputable def literalSuccessorOracle (n : ℕ) : Semisentence FixedSatLanguage 1 :=
  secondOracle fixedSatInclusion literalOldOracle (compactStage (n+1))

theorem literalSuccessor_PA (n : ℕ) :
    ∀ p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class (V:=M), p ∈ (literalSuccessorBase n).Δ₁Class :=
  fun p hp => cutBase_includes_old (compactStage (n+1)) (compactStage_sentential (n+1))
    (compactStage_includes_PA (n+1) p hp)

theorem literalSuccessor_sentential (n : ℕ) :
    ∀ p ∈ (literalSuccessorBase n).Δ₁Class (V:=M), L.IsSentence p :=
  fun _ hp => cutBase_sentential _ hp

theorem literalSuccessor_accepted_RFN (n : ℕ) (a : M) :
    uniformReflectionCode (compactStage n) 2 (guardedSat (satUnary a)).val ∈
      (literalSuccessorBase n).Δ₁Class := by
  apply cutBase_includes_old _ (compactStage_sentential (n+1))
  apply (compactStage_succ_class n _).mpr
  exact (fullNextClass_exact (compactStage n) _).mpr (Or.inr (nativeFullReflection_all
    (compactStage n) 2 _ (guardedSat_closed _ (satUnary_closed a))))

theorem literalSuccessor_sentences (n : ℕ) (S : M → M → Prop) :
    letI := fixedSatStructure S
    ∀ p : M, (literalSuccessorOracle n).Evalb ![p] → L.IsSentence p := by
  letI := fixedSatStructure S
  exact secondOracle_sentence fixedSatInclusion literalOldOracle (compactStage (n+1))
    (fixedSatStructure_reduct S)

theorem literalSuccessor_above (n : ℕ) (S : M → M → Prop) :
    letI := fixedSatStructure S
    ∀ x : M, (literalSuccessorOracle n).Evalb ![aboveOld x] := by
  letI := fixedSatStructure S
  intro x
  apply (secondOracle_iff fixedSatInclusion literalOldOracle (compactStage (n+1))
    (fixedSatStructure_reduct S) _).mpr
  exact Or.inr (Or.inr ((aboveOldAxiom_iff _).mpr ⟨x,rfl⟩))

variable {c : M} {S : M → M → Prop} {n : ℕ}

theorem literalSuccessor_accepts (h : LiteralStage (n+2) c S) :
    letI := fixedSatStructure S
    ∀ p, oldDiagram (L:=ℒₒᵣ) (SigmaPullback c 0) S p → (literalSuccessorOracle n).Evalb ![p] := by
  letI := fixedSatStructure S
  intro p hp
  apply (secondOracle_iff fixedSatInclusion literalOldOracle (compactStage (n+1))
    (fixedSatStructure_reduct S) _).mpr
  exact Or.inl ⟨hp.1,(literalOldOracle_iff h.scope p).mpr hp⟩

theorem literalSuccessor_diagram (h : LiteralStage (n+2) c S) :
    letI := fixedSatStructure S
    ArithmeticDiagramAccepted (M:=M) (literalSuccessorOracle n) := by
  letI := fixedSatStructure S
  exact literalCS_diagram h.big h.cs (literalSuccessorOracle n) (literalSuccessor_accepts h)

theorem literalSuccessor_consistent (h : LiteralStage (n+2) c S) :
    letI := fixedSatStructure S
    RelativeConsistent (literalSuccessorBase n) (fun p : M => (literalSuccessorOracle n).Evalb ![p]) := by
  letI := fixedSatStructure S
  letI := fixedSatStructure_oring S
  have hd : ArithmeticDiagramAccepted (M:=M) literalOldOracle :=
    literalCS_diagram h.big h.cs literalOldOracle (fun p => (literalOldOracle_iff h.scope p).mpr)
  exact compactStage_mixed_from_GR fixedSatInclusion (fixedSatStructure_reduct S) h.ind
    literalOldOracle hd (n+1) c S (literalOldOracle_iff h.scope) (literalCS_falsum h.cs) h.gr

end TruthLib.RigidityArithmeticUpper.CutLanguage
