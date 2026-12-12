import TruthLib.RigidityGenericSeed
import TruthLib.RigidityCompactStageQuotes
import TruthLib.RigidityReflectionNativeStageTrace

namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace RigidityCompactStages

set_option maxHeartbeats 600000
set_option linter.unnecessarySimpa false
attribute [local irreducible] compactPA compactPAMinus compactQuoteList

noncomputable def compactStartTree : RigidityCompactLiteral.CodeTree :=
  .pair (RigidityCompactLiteral.formulaTree compactPA.ch.sigma.val)
    (RigidityCompactLiteral.formulaTree compactPA.ch.pi.val)

theorem compactStartTree_exact {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    (compactStartTree.value : V) = ⟪(⌜compactPA.ch.sigma.val⌝ : V),(⌜compactPA.ch.pi.val⌝ : V)⟫ := by
  exact congrArg₂ (fun (a b : V) => ⟪a,b⟫)
    (RigidityCompactLiteral.formulaTree_value compactPA.ch.sigma.val)
    (RigidityCompactLiteral.formulaTree_value compactPA.ch.pi.val)

attribute [local irreducible] compactStartTree


attribute [local irreducible] specifiedStageStep modelStageStep seedBlueprint seedConstruction
noncomputable abbrev stageSeedBlueprint := seedBlueprint specifiedStageStep

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable abbrev stageSeedConstruction : PR.Construction V stageSeedBlueprint :=
  seedConstruction specifiedStageStep modelStageStep specifiedStageStep_exact

noncomputable def nativeCompactStage (n : V) : V :=
  (stageSeedConstruction (V := V)).result ![compactStartTree.value] n

@[simp] theorem nativeCompactStage_zero : nativeCompactStage (0 : V) = (compactStartTree.value : V) := by
  exact seed_result_zero specifiedStageStep modelStageStep specifiedStageStep_exact _

@[simp] theorem nativeCompactStage_succ (n : V) :
    nativeCompactStage (n+1) = modelStageStep (nativeCompactStage n) := by
  exact seed_result_succ specifiedStageStep modelStageStep specifiedStageStep_exact _ _

attribute [local irreducible] RigidityCompactLiteral.CodeTree.graph

noncomputable def nativeCompactStageDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y n. ∃ s, !compactStartTree.graph s ∧ !stageSeedBlueprint.resultDef y n s”

instance nativeCompactStage_defined :
    𝚺ᴬ₁-Function₁ (nativeCompactStage : V → V) via nativeCompactStageDef :=
  .mk fun v => by
    have hs (s : V) := RigidityCompactLiteral.CodeTree.graph_exact (V := V) compactStartTree s
    simp only [nativeCompactStageDef,Semiformula.Evalb]
    simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
      Function.comp_def,hs,(stageSeedConstruction (V := V)).result_defined_iff,nativeCompactStage]
instance nativeCompactStage_definable : 𝚺ᴬ₁-Function₁ (nativeCompactStage : V → V) :=
  nativeCompactStage_defined.to_definable

attribute [local irreducible] nativeCompactStage nativeCompactStageDef

theorem nativeCompactStage_legal (n : V) :
    IsSemiformula ℒₒᵣ 1 (π₁ (nativeCompactStage n)) ∧ IsSemiformula ℒₒᵣ 1 (π₂ (nativeCompactStage n)) := by
  induction n using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    rw [nativeCompactStage_zero,compactStartTree_exact,pi₁_pair,pi₂_pair]
    exact ⟨by simpa using (Sentence.quote_isSemiformula (V := V) compactPA.ch.sigma.val),
      by simpa using (Sentence.quote_isSemiformula (V := V) compactPA.ch.pi.val)⟩
  case succ n ih =>
    rw [nativeCompactStage_succ]
    exact modelStageStep_legal _ ih.1 ih.2


end

theorem nativeCompactStage_nat (n : ℕ) :
    nativeCompactStage n = (⟪(compactStageCodes n).1,(compactStageCodes n).2⟫ : ℕ) := by
  induction n with
  | zero =>
    rw [nativeCompactStage_zero,compactStartTree_exact]
    rfl
  | succ n ih =>
    rw [nativeCompactStage_succ,ih,modelStageStep_nat,compactStageCore_quote]

#print axioms nativeCompactStage_nat
end RigidityCompactStages
end TruthLib.RigidityFullReflection
