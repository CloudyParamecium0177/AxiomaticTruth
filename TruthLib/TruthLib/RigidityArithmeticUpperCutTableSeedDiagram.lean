import TruthLib.RigidityArithmeticUpperCutTableSeedTemplate
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize
open TruthLib.RigidityFullReflection

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 900000
set_option maxRecDepth 1600
set_option linter.style.haveILetI false

/-- Scoped correctness at genuine standard templates, uniformly in the
old numeral parameters.  The proof is the reflection instance for the
standard implication with an extra parameter naming the instance code. -/
theorem seed_accepts_diagram (hΩ : M↓[ℒₒᵣ] ⊧* omega) (k : ℕ)
    {l : ℕ} (σ : ArithmeticSemisentence l) (v : Fin l → M)
    (hv : M ⊧/v σ)
    (hr : SigmaPullback (k:M) 0 (substNumerals (⌜σ⌝:M) v)) :
    seedAccepted k (substNumerals (⌜σ⌝:M) v) := by
  let p := substNumerals (⌜σ⌝:M) v
  let P := (⌜σ⌝ : Bootstrapping.Semiformula M ℒₒᵣ l).subst (fun i => (𝕹 (v i) : Term M ℒₒᵣ))
  have hp : (ℒₒᵣ).IsSentence p := by
    dsimp [p]
    rw [substNumerals_eq_subst]
    exact elementaryLeaf_sentence ⟨l,σ,v,hv,rfl⟩
  refine ⟨hp,hr,?_⟩
  let ψ : ArithmeticSemisentence (l+1) :=
    (Rew.subst (fun i : Fin l => #i.succ) ▹ σ) 🡒 (seedStandard k)/[#0]
  have he : (⟨p,hp.isSemiformula⟩ : Formula M ℒₒᵣ) = P :=
    Bootstrapping.Semiformula.ext (substNumerals_eq_subst σ v)
  have hf := K_left (seed_template_proof 0 k hp hr)
  rw [he] at hf
  have hψ : M ⊧/![] ((compactStage 0).uniformReflectionSchema ψ) :=
    models_iff.mp ((models_theory_iff.mp (seed_compact_reflects hΩ 0)) _ ⟨l+1,ψ,trivial,rfl⟩)
  have hcode : Provable (compactStage 0) (substNumerals (⌜ψ⌝ : M) (p :> v)) := by
    rw [substNumerals_eq_subst]
    apply tprovable_iff_provable.mp
    simpa [ψ,P,inst,typed_quote_rew_subst,Bootstrapping.Semiformula.substs_substs,
      Matrix.vecHead,Matrix.vecTail,Matrix.constant_eq_singleton] using hf
  have h := (models_uniformReflectionSchema_iff (compactStage 0) ψ).mp hψ (p :> v) hcode
  have hi : (M ⊧/v σ) → M ⊧/![p] (seedStandard k) := by
    simpa [ψ,LogicalConnective.Prop.arrow_eq,FirstOrder.Semiformula.eval_substs,
      FirstOrder.Semiformula.Evalb,Matrix.constant_eq_singleton,Function.comp_def,Matrix.comp_vecCons''] using h
  exact hi hv

end TruthLib.RigidityArithmeticUpper.CutLanguage
