import PropSnd.NumeralRule.NativeExpandedRigidity
import PropSnd.NumeralRule.NativeExpandedBase

/-! The same closed program for the theory with or without an explicit
simultaneous-regularity sentence. The domain condition is retained.
The changing internal sentence exceeds every standard natural number. -/
namespace PropSnd.NumeralRule.NativeExpanded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PositiveHistory PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-- Unfolded existential endpoint. The `Program` witness is fixed before
all arithmetic structures and has a PA-provably total single-valued graph. -/
theorem counterexample :
    ∃ ρ : Program, Primrec (Native.run ρ) ∧ Primrec (fun n : ℕ => ρ.eval n) ∧
      ProvablyFunctional ρ.graph.val ∧
      (∀ n : ℕ, Native.run ρ n = n) ∧
      (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ), ρ.eval (n:V) = (n:V)) ∧
      (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (s : V), ¬Code.Sent s → ρ.eval s = s) ∧
      (𝗣𝗔 ⊢ preservesSentenceCodes ρ) ∧
      (𝗣𝗔 ⊢ Tags.idempotenceSentence ρ) ∧
      (rigidityTheory ⊢ compositionalPreimage ρ) ∧
      (¬ rigidityTheory ⊢ rigiditySentence ρ) ∧
      (CT0 ⊢ compositionalPreimage ρ) ∧
      (¬ CT0 ⊢ rigiditySentence ρ) ∧
      (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (U : V → Prop),
        (expanded U).toStruc ⊧* rigidityTheory →
        (expanded fun s => U (ρ.eval s)).toStruc ⊧* rigidityTheory) ∧
      (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (U : V → Prop),
        (expanded U).toStruc ⊧* CT0 →
        let S := fun s => U (ρ.eval s)
        Simul.Reg U ∧ (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S) ∧
      (∃ (V : Type) (_ : ORingStructure V) (_ : V ⊧ₘ* 𝗣𝗔) (_ : Countable V) (U : V → Prop),
        (expanded U).toStruc ⊧* CT0 ∧ Simul.Reg U ∧
        let S := fun s => U (ρ.eval s)
        (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S ∧
          ∃ e : V, Code.Sent e ∧ (∀ n : ℕ, (n:V) < e) ∧ U e ∧ ¬ S e) := by
  obtain ⟨ρ,pr,fixN,fixV,off,sent,idem,comp,notrig,pres,wit⟩ := idempotent_counterexample
  refine ⟨ρ,pr,pr.of_eq (Native.run_correct ρ),provablyFunctional_program ρ,
    fun n => (Native.run_correct ρ n).trans (fixN n),fixV,off,sent,idem,comp,notrig,
    (NativeRankSource.same_theory _).mp comp,
    fun h => notrig ((NativeRankSource.same_theory _).mpr h),?_,?_,?_⟩
  · intro V _ _ U ct
    obtain ⟨h,rg⟩ := (models_rigidityTheory _).mp ct
    exact (models_rigidityTheory _).mpr (pres V U h rg)
  · intro V _ _ U h
    have rg := NativeRankSource.raw_reg h
    exact ⟨rg,pres V U h rg⟩
  · obtain ⟨V,ar,pa,co,U,ct,rg,ct',rg',e,hs,yes,no⟩ := wit
    letI : ORingStructure V := ar
    letI : V ⊧ₘ* 𝗣𝗔 := pa
    exact ⟨V,ar,pa,co,U,ct,rg,ct',rg',e,hs,changed_nonstandard ρ (fixV V) U e yes no,yes,no⟩

end
end PropSnd.NumeralRule.NativeExpanded
