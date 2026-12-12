import TruthLib.RigidityReflectionMacroGraph

/-! A concrete primitive-recursion blueprint over the two native
axiom-formula codes. This gives an arithmetical stage trace in every
IΣ₁ model and matches the unrestricted external stage compiler. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private noncomputable def start : ℕ := ⟪(stageCodes 0).1,(stageCodes 0).2⟫
private noncomputable def sTemplate : ℕ := ⌜sigmaTemplate⌝
private noncomputable def pTemplate : ℕ := ⌜piTemplate⌝
attribute [local irreducible] start sTemplate pTemplate

noncomputable def specifiedStageStep : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “z x. ∃ s, ∃ p, !pairDef x s p ∧
    ∃ c, !provM.graph c s p ∧
    ∃ ps, !(ssnumParams 1) ps ↑sTemplate c ∧
    ∃ pp, !(ssnumParams 1) pp ↑pTemplate c ∧
    ∃ s', !qqOrDef s' s ps ∧
    ∃ p', !qqOrDef p' p pp ∧ !pairDef z s' p'”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelStageStep (x : V) : V :=
  let s := π₁ x
  let p := π₂ x
  let c := provM.modelRaw s p
  ⟪s ^⋎ substNumeralParams 1 (sTemplate : V) c,
    p ^⋎ substNumeralParams 1 (pTemplate : V) c⟫

theorem specifiedStageStep_exact (z x : V) :
    (V ⊧/![z,x] specifiedStageStep.val) ↔ z = modelStageStep x := by
  simp [specifiedStageStep, Macro.graph_exact, modelStageStep, Semiformula.Evalb,
    numeral_eq_natCast]
  constructor
  · rintro ⟨s,p,h,rfl⟩
    simp [h]
  · intro h
    exact ⟨π₁ x,π₂ x,by simp,by simpa using h⟩

noncomputable def stageBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “z. z = ↑start”
  succ := .mkSigma “z x j. !specifiedStageStep z x”

noncomputable def stageConstruction : PR.Construction V stageBlueprint where
  zero := fun _ => (start : V)
  succ := fun _ _ x => modelStageStep x
  zero_defined := .mk fun v => by simp [stageBlueprint, numeral_eq_natCast, Semiformula.Evalb]
  succ_defined := .mk fun v => by simp [stageBlueprint, specifiedStageStep_exact, Semiformula.Evalb]

noncomputable def specifiedStage (n : V) : V := (stageConstruction (V := V)).result ![] n

@[simp] theorem specifiedStage_zero : specifiedStage (0 : V) = (start : V) := by
  simp [specifiedStage,stageConstruction]

@[simp] theorem specifiedStage_succ (n : V) :
    specifiedStage (n+1) = modelStageStep (specifiedStage n) := by
  simp [specifiedStage,stageConstruction]

noncomputable def specifiedStageSigmaGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s n. ∃ x, !stageBlueprint.resultDef x n ∧ !pi₁Def s x”

theorem specifiedStageSigma_exact (s n : V) :
    (V ⊧/![s,n] specifiedStageSigmaGraph.val) ↔ s = π₁ (specifiedStage n) := by
  simp [specifiedStageSigmaGraph, Semiformula.Evalb, specifiedStage,
    (stageConstruction (V := V)).result_defined_iff, Matrix.empty_eq]

/-- An explicit finite trace of the specified stage machine. -/
theorem specifiedStage_trace (z n : V) :
    (∃ tr : V, (V ⊧/![tr] stageBlueprint.cseqDef.val) ∧ ⟪n,z⟫ ∈ tr) ↔
    z = specifiedStage n := by
  rw [specifiedStage, (stageConstruction (V := V)).result_graph]
  apply exists_congr
  intro tr
  have ht := (stageConstruction (V := V)).cseq_defined_iff (![tr] : Fin 1 → V)
  simpa [Matrix.empty_eq] using and_congr ht Iff.rfl

theorem modelStageStep_nat (x : ℕ × ℕ) :
    modelStageStep (⟪x.1,x.2⟫ : ℕ) = (⟪(stageCore x).1,(stageCore x).2⟫ : ℕ) := by
  simp [modelStageStep, stageCore, nextAxiomCodes, reflectionSigmaRaw, reflectionPiRaw, sTemplate, pTemplate,
    Macro.modelRaw_nat, provRaw]

theorem specifiedStage_nat (n : ℕ) :
    specifiedStage n = (⟪(stageCodes n).1,(stageCodes n).2⟫ : ℕ) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [specifiedStage_succ, ih, modelStageStep_nat, stageCore_quote]

theorem specifiedStageSigma_nat (s n : ℕ) :
    (ℕ ⊧/![s,n] specifiedStageSigmaGraph.val) ↔ s = (stageCodes n).1 := by
  rw [specifiedStageSigma_exact, specifiedStage_nat, pi₁_pair]

end TruthLib.RigidityFullReflection
