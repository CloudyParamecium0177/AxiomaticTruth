import TruthLib.RigidityArithmeticUpperCutTableStandardTruth
import TruthLib.RigidityArithmeticUpperCutTablePredecessors
import TruthLib.RigidityArithmeticUpperSatFixedOracleInduction

/-! A reusable stage records exactly the six actual scoped clauses,
the reader's domain, expanded induction and scoped reflection. The
positive diagram is *derived* by disquotation, not part of the input. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600
set_option linter.style.haveILetI false

structure LiteralStage (n : ℕ) (c : M) (S : M → M → Prop) : Prop where
  big : ∀ k : ℕ, (k:M) ≤ c
  cs : LiteralCS c S
  scope : ∀ p e, S p e → SigmaPullback c (len e) p
  ind : letI := fixedSatStructure S
        M↓[FixedSatLanguage] ⊧* InductionScheme FixedSatLanguage (fun _ => True)
  gr : ∀ p : M, (ℒₒᵣ).IsSentence p → SigmaPullback c 0 p →
    RelativeProvable (compactStage n) (oldDiagram (L:=ℒₒᵣ) (SigmaPullback c 0) S) p → S p 0

noncomputable def literalOldOracle : Semisentence FixedSatLanguage 1 :=
  FirstOrder.Semiformula.lMap fixedSatInclusion (Arithmetic.Bootstrapping.isSentence ℒₒᵣ).sigma.val ⋏
    (FirstOrder.Semiformula.rel (.inr FixedSatRel.sat) ![#0,‘0’] : Semisentence FixedSatLanguage 1)

variable {c : M} {S : M → M → Prop}

theorem literalOldOracle_iff (sc : ∀ p e, S p e → SigmaPullback c (len e) p) (p : M) :
    letI := fixedSatStructure S
    literalOldOracle.Evalb ![p] ↔ oldDiagram (L:=ℒₒᵣ) (SigmaPullback c 0) S p := by
  letI := fixedSatStructure S
  have hh := fixedSatStructure_reduct S
  simp [literalOldOracle,FirstOrder.Semiformula.Evalb,eval_lift fixedSatInclusion hh,oldDiagram]
  intro _
  change S p 0 ↔ SigmaPullback c 0 p ∧ S p 0
  exact ⟨fun h => ⟨by simpa using sc p 0 h,h⟩,And.right⟩

theorem literalOldDiagram_locallyCoded (sc : ∀ p e, S p e → SigmaPullback c (len e) p)
    (ind : letI := fixedSatStructure S
           M↓[FixedSatLanguage] ⊧* InductionScheme FixedSatLanguage (fun _ => True)) :
    LocallyCoded (oldDiagram (L:=ℒₒᵣ) (SigmaPullback c 0) S) := by
  letI := fixedSatStructure S
  letI := fixedSatStructure_oring S
  let lt : Semisentence FixedSatLanguage 2 := FirstOrder.Semiformula.lMap fixedSatInclusion “x y. x < y”
  let bit : Semisentence FixedSatLanguage 2 := FirstOrder.Semiformula.lMap fixedSatInclusion “x y. x ∈ y”
  have hh := fixedSatStructure_reduct S
  apply locallyCoded_of_inductionScheme literalOldOracle lt bit (literalOldOracle_iff sc) ?_ ?_ ind
  · intro i j
    simp [lt,FirstOrder.Semiformula.Evalb,eval_lift fixedSatInclusion hh]
  · intro i j
    simp [bit,FirstOrder.Semiformula.Evalb,eval_lift fixedSatInclusion hh]

/-- Re-use the identical native proof certificate and its old oracle
leaves. Only the ten-way axiom branch has to be enlarged. -/
theorem relativeProvable_compact_of_PA (n : ℕ) {A : M → Prop} {p : M}
    (h : RelativeProvable (𝗣𝗔 : ArithmeticTheory) A p) :
    RelativeProvable (compactStage n) A p := by
  obtain ⟨d,hd,b,hd',hb⟩ := h
  refine ⟨d,hd,b,hd',?_⟩
  intro e he
  obtain ⟨hle,hstep⟩ := hb e he
  refine ⟨hle,?_⟩
  rcases hstep with ⟨hf,h⟩|h
  · refine Or.inl ⟨hf,?_⟩
    rcases h with (h | h | h | h | h | h | h | h | h | ⟨s,q,heq,hq,ha⟩)
    · disj 1; exact h
    · disj 2; exact h
    · disj 3; exact h
    · disj 4; exact h
    · disj 5; exact h
    · disj 6; exact h
    · disj 7; exact h
    · disj 8; exact h
    · disj 9; exact h
    · disj 10; exact ⟨s,q,heq,hq,compactStage_includes_PA n _ ha⟩
  · exact Or.inr h

theorem literalStage_PA_GR {n : ℕ} (h : LiteralStage n c S) :
    ∀ p, (ℒₒᵣ).IsSentence p → SigmaPullback c 0 p →
      RelativeProvable (𝗣𝗔 : ArithmeticTheory) (oldDiagram (L:=ℒₒᵣ) (SigmaPullback c 0) S) p → S p 0 :=
  fun p hp hr hpr => h.gr p hp hr (relativeProvable_compact_of_PA n hpr)

theorem literalStage_of_leaf (n : ℕ)
    (big : ∀ k : ℕ, (k:M) ≤ c) (cs : LiteralCS c S)
    (sc : ∀ p e, S p e → SigmaPullback c (len e) p)
    (ind : letI := fixedSatStructure S
           M↓[FixedSatLanguage] ⊧* InductionScheme FixedSatLanguage (fun _ => True))
    (leaf : @FirstOrder.Semiformula.Evalb L M 0
      (cutFirstInterpretation inferInstance c S) ![] (cutoffGR (compactStage n))) :
    LiteralStage n c S := by
  refine ⟨big,cs,sc,ind,?_⟩
  intro p hp hr hpr
  letI : Tarski.Structure L M := cutFirstInterpretation inferInstance c S
  apply (cutoffGR_readout (compactStage n) (cutFirstInterpretation_lMap _ c S)).mp leaf p ⟨hp,hr⟩
  obtain ⟨f,hf,hpf⟩ := (relativeProvable_iff_finite (compactStage n)
    (literalOldDiagram_locallyCoded sc ind) p).mp hpr
  exact ⟨f,hpf,fun q hq => ⟨(hf q hq).1,(hf q hq).2.2⟩⟩

end TruthLib.RigidityArithmeticUpper.CutLanguage
