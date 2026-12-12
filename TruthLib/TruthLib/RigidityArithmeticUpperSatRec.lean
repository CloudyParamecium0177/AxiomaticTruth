import TruthLib.RigidityArithmeticUpperSatCodeStep
import Foundation.FirstOrder.Arithmetic.HFS.PRF

/-! Paired native code recursion for the internally iterated block reader. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private noncomputable def readerBlueprint : PR.Blueprint 3 where
  zero := .mkSigma “y base sig pi. !pairDef y base base”
  succ := .mkSigma “y z i base sig pi. ∃ s p s' p', !pi₁Def s z ∧ !pi₂Def p z ∧
    !sigmaStepGraph s' sig p ∧ !piStepGraph p' pi s ∧ !pairDef y s' p'”

private noncomputable def readerConstruction : PR.Construction M readerBlueprint where
  zero w := ⟪w 0,w 0⟫
  succ w _ z := ⟪sigmaStep (w 1) (π₂ z),piStep (w 2) (π₁ z)⟫
  zero_defined := .mk fun _ => by simp [readerBlueprint]
  succ_defined := .mk fun _ => by simp [readerBlueprint,sigmaStepGraph_iff,piStepGraph_iff]

noncomputable def makeReader (base sig pi a : M) : M :=
  readerConstruction.result ![base,sig,pi] a

@[simp] theorem makeReader_zero (b s p : M) :
    makeReader b s p 0 = ⟪b,b⟫ := by
  rw [makeReader,PR.Construction.result_zero]
  rfl

@[simp] theorem makeReader_succ (b s p a : M) :
    makeReader b s p (a+1) =
      ⟪sigmaStep s (π₂ (makeReader b s p a)),piStep p (π₁ (makeReader b s p a))⟫ := by
  rw [makeReader,PR.Construction.result_succ]
  rfl

noncomputable def makeReaderGraph : 𝚺ᴬ₁.Semisentence 5 :=
  readerBlueprint.resultDef.rew (Rew.subst ![#0,#4,#1,#2,#3])

theorem makeReaderGraph_iff (z b s p a : M) :
    makeReaderGraph.val.Eval ![z,b,s,p,a] Empty.elim ↔ z = makeReader b s p a := by
  have hv : (b :> s :> fun _ : Fin 1 => p) = (![b,s,p] : Fin 3 → M) := by
    apply funext
    simp [Fin.forall_fin_succ]
  simp [makeReaderGraph,makeReader,(readerConstruction (M := M)).result_defined_iff,Matrix.comp_vecCons',hv]

instance makeReader.definable : 𝚺ᴬ₁-Function₄ (makeReader : M → M → M → M → M) :=
  (show 𝚺ᴬ₁-Function₄ (makeReader : M → M → M → M → M) via makeReaderGraph from .mk fun v => by
    have h : (![v 0,v 1,v 2,v 3,v 4] : Fin 5 → M) = v := by apply funext; simp [Fin.forall_fin_succ]
    rw [←h]
    exact makeReaderGraph_iff (v 0) (v 1) (v 2) (v 3) (v 4)).to_definable

theorem makeReader_wellFormed {b s p : M} (a : M)
    (hb : IsSemiformula ℒₒᵣ (3:M) b) (hs : IsSemiformula ℒₒᵣ (6:M) s)
    (hp : IsSemiformula ℒₒᵣ (6:M) p) :
    IsSemiformula ℒₒᵣ (3:M) (π₁ (makeReader b s p a)) ∧
      IsSemiformula ℒₒᵣ 3 (π₂ (makeReader b s p a)) := by
  induction a using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa only [makeReader_zero,pi₁_pair,pi₂_pair] using And.intro hb hb
  case succ a ih =>
    rw [makeReader_succ,pi₁_pair,pi₂_pair]
    exact ⟨sigmaStep_wellFormed hs ih.2,piStep_wellFormed hp ih.1⟩

end TruthLib.RigidityArithmeticUpper.SatBlock
