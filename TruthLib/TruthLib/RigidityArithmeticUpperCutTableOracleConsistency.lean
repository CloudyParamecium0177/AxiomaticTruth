import TruthLib.RigidityArithmeticUpperCutTableOracle
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
open TruthLib.RigidityFullReflection

variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (hd : ArithmeticDiagramAccepted (M := M) oracle)

set_option maxHeartbeats 1100000
set_option maxRecDepth 1500


include ι hι ind hA hd in
theorem secondOracle_consistent (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]
    (hPA : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ∀ p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class (V := V), p ∈ T.Δ₁Class)
    (hT : ∀ p ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence p)
    (h0 : RelativeConsistent (cutBase (fullNext T)) (fun p : M => oracle.Evalb ![p])) :
    RelativeConsistent (cutBase T) (fun p : M => (secondOracle ι oracle T).Evalb ![p]) := by
  let U := cutBase (fullNext T)
  letI : U.Δ₁ := inferInstanceAs (cutBase (fullNext T)).Δ₁
  letI : 𝗘𝗤 L ⪯ U := inferInstanceAs (𝗘𝗤 L ⪯ cutBase (fullNext T))
  have ht : ∀ p ∈ T.Δ₁Class (V := M), p ∈ U.Δ₁Class :=
    fun _ hp => lower_axiom_cutSuccessor T hT hp
  have ax : ∀ p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class (V := M), p ∈ U.Δ₁Class :=
    fun p hp => ht p (hPA M p hp)
  have hU : ∀ q ∈ U.Δ₁Class (V := M), L.IsSentence q :=
    fun _ hq => cutBase_sentential (fullNext T) hq
  apply (relativeConsistent_iff_finite (cutBase T) (secondOracle_locallyCoded ι oracle T hι ind)).mpr
  intro f hf
  apply cutProof_finite_consistent U ax ι hι ind oracle hU hA h0 f (cutBase T)
  intro p hp
  rcases hp with h|h
  · exact ⟨cutBase_sentential T h,mixed_base_leaf U ax ι hι ind oracle hU hA h0 f T hT ht h⟩
  refine ⟨secondOracle_sentence ι oracle T hι p (hf p h),?_⟩
  rcases (secondOracle_iff ι oracle T hι p).mp (hf p h) with ha | (hg|hs) | hb
  · exact (cutTable_old_readout U ax ι hι ind oracle hU hA h0 f ha.1.1).mpr
      (relativeHenkinSet_oracle_axiom U ι hι ind oracle hU hA h0 ha.2)
  · exact mixed_GR_leaf U ax ι hι ind oracle hU hA h0 hd T hPA f (guardedSat_accepted T f) hg
  · exact mixed_CS_leaf U ax ι hι ind oracle hU hA h0 hd f hs
  · obtain ⟨b,rfl⟩ := (aboveOldAxiom_iff p).mp hb
    exact (cutTable_aboveOld U ax ι hι ind oracle hU hA h0 hd f b).mpr
      ((lt_aboveOld b).trans (lt_of_mem h))

include ι hι ind hA hd in
theorem compactStage_secondOracle (n : ℕ)
    (h0 : RelativeConsistent (cutBase (fullNext (compactStage n))) (fun p : M => oracle.Evalb ![p])) :
    RelativeConsistent (cutBase (compactStage n))
      (fun p : M => (secondOracle ι oracle (compactStage n)).Evalb ![p]) := by
  letI : 𝗜𝚺₁ ⪯ compactStage n := WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance
    (WeakerThan.ofSubset (compactStage_containsPA n))
  exact secondOracle_consistent ι hι ind oracle hA hd (compactStage n)
    (fun _ _ _ => compactStage_includes_PA n) (compactStage_sentential n) h0

include ι hι ind hA hd in
theorem compactStage_second_prolongation (n : ℕ)
    (h0 : RelativeConsistent (cutBase (fullNext (compactStage n))) (fun p : M => oracle.Evalb ![p]))
    {scope : M → Prop} {S : M → M → Prop}
    (old : ∀ p, oldDiagram (L := ℒₒᵣ) scope S p → oracle.Evalb ![p]) :
    RelativeConsistent (cutBase (compactStage n))
      (prolongationAxiom scope S elementaryLeaf
        (fun q => cutoffCSLeafAxiom q ∨ cutoffGRAxiom (compactStage n) q)) := by
  rintro ⟨d,he,b,hb,hs⟩
  apply compactStage_secondOracle ι hι ind oracle hA hd n h0
  refine ⟨d,he,b,hb,?_⟩
  intro e h
  obtain ⟨he',hstep⟩ := hs e h
  refine ⟨he',?_⟩
  rcases hstep with hn|⟨s,p,rfl,hf,hp,ha⟩
  · exact Or.inl hn
  · exact Or.inr ⟨s,p,rfl,hf,hp,secondOracle_contains ι oracle (compactStage n) hι hd old ha⟩

end TruthLib.RigidityArithmeticUpper.CutLanguage
