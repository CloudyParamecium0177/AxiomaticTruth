import TruthLib.RigidityArithmeticUpperCutTableSeedFullDiagram
import TruthLib.RigidityArithmeticUpperTowerLiteral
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
open Tower

theorem seed_big_image {N : Type} [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (e : M → N) (a : M) (ha : ∀ k : ℕ, (k:M) ≤ a)
    (el : ∀ φ : ArithmeticSemisentence 1, (N ⊧/(e ∘ ![a]) φ) ↔ (M ⊧/![a] φ)) :
    ∀ k : ℕ, (k:N) ≤ e a := by
  intro k
  have h := el (“x. ↑k ≤ x” : ArithmeticSemisentence 1)
  simpa [FirstOrder.Semiformula.Evalb,Arithmetic.numeral_eq_natCast] using h.mpr
    (by simpa [FirstOrder.Semiformula.Evalb,Arithmetic.numeral_eq_natCast] using ha k)

/-- Initial Henkin expansion: here we only need an elementary
arithmetic embedding. Proper *end* extension is required, and obtained,
at each later step between literal stages. -/
theorem seed_node_from_arithmetic
    (n : ℕ) (Q : M → M → Prop) (a : M) (ha : ∀ k : ℕ, (k:M) ≤ a)
    (ind : letI := fixedSatStructure Q
      M↓[FixedSatLanguage] ⊧* InductionScheme FixedSatLanguage (fun _ => True))
    (hs : ∀ p : M, Q p 0 → (ℒₒᵣ).IsSentence p)
    (hc : RelativeConsistent (compactStage (n+2)) (fun p : M => Q p 0))
    (hd : letI := fixedSatStructure Q
      ArithmeticDiagramAccepted (M:=M) seedAtom) :
    ∃ A : Node, LiteralStage n A.cut A.sat ∧
      ∀ φ : ArithmeticSentence, (A.carrier↓[ℒₒᵣ] ⊧ φ ↔ M↓[ℒₒᵣ] ⊧ φ) := by
  letI := fixedSatStructure Q
  letI := fixedSatStructure_oring Q
  let ι := fixedSatInclusion
  have hι := fixedSatStructure_reduct Q
  let U := literalSuccessorBase n
  let O := secondOracle ι seedAtom (compactStage (n+1))
  have ax := literalSuccessor_PA (M:=M) n
  have hU := literalSuccessor_sentential (M:=M) n
  have hA := secondOracle_sentence ι seedAtom (compactStage (n+1)) hι
  have h0 := compactStage_mixed_from_arithmetic ι hι ind seedAtom hd (n+1) hs hc
  have hD := secondOracle_diagram ι seedAtom (compactStage (n+1)) hι hd
  let A := literal_node U ax ι hι ind O hU hA h0 hD a
  letI := relativeCutORing U ι hι ind O hU hA h0
  letI := relativeCutPA U ax ι hι ind O hU hA h0 hD
  refine ⟨A,?_,fun φ => (IsElementary.models_iff
    (relativeCutEmbedding_elementary U ax ι hι ind O hU hA h0 hD) φ)⟩
  letI : 𝗜𝚺₁ ⪯ compactStage n := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance
    (WeakerThan.ofSubset (compactStage_containsPA n))
  apply literalStage_of_leaf n
  · apply seed_big_image (relativeCutPoint U ι hι ind O hU hA h0) a ha
    intro φ
    have h := relative_cut_elementary_semantics U ax ι hι ind O hU hA h0 hD φ ![a]
    rw [← relativeCutORing_structure U ι hι ind O hU hA h0] at h
    exact h
  · exact firstStage_models_CSLeafCodes U ax ι hι ind O hU hA h0 hD a
  · intro p e h
    exact ((relative_satA_actual U ax ι hι ind O hU hA h0 hD a p e).mp h).1
  · exact literalCutSat_expanded_induction U ax ι hι ind O hU hA h0 a
  · exact firstStage_models_GR U ax ι hι ind O hU hA h0 hD (compactStage n)
      (fun _ _ _ => compactStage_includes_PA n) a (literalSuccessor_accepted_RFN n a)

attribute [local instance] seedRawStr seedRawEq seedOps seed_pa

theorem seed_node_theory (hΩ : M↓[ℒₒᵣ] ⊧* omega) (n : ℕ) :
    ∃ A : Node, LiteralStage n A.cut A.sat ∧
      ∀ φ : ArithmeticSentence, (A.carrier↓[ℒₒᵣ] ⊧ φ ↔ M↓[ℒₒᵣ] ⊧ φ) := by
  obtain ⟨A,hA,ht⟩ := seed_node_from_arithmetic n (seedQ (M:=M))
    (seedMk (fun k : ℕ => (k:M))) seed_big seed_expanded_induction
    seed_product_sentential (seed_product_consistent hΩ (n+2)) (seed_product_diagram hΩ)
  exact ⟨A,hA,fun φ => (ht φ).trans (seed_models φ)⟩

theorem seed_node (hΩ : M↓[ℒₒᵣ] ⊧* omega) {φ : ArithmeticSentence} (hφ : M↓[ℒₒᵣ] ⊧ φ) (n : ℕ) :
    ∃ A : Node, LiteralStage n A.cut A.sat ∧ A.carrier↓[ℒₒᵣ] ⊧ φ := by
  obtain ⟨A,hA,ht⟩ := seed_node_theory hΩ n
  exact ⟨A,hA,(ht φ).mpr hφ⟩

end TruthLib.RigidityArithmeticUpper.CutLanguage
