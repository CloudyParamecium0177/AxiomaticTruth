import PropSnd.NumeralRule.NativeExpandedUntyped

/-! A single transformation and a single countable separating model
work simultaneously in the typed and untyped presentations, with or
without the explicit REG requirement. -/
namespace PropSnd.NumeralRule.NativeExpanded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PositiveHistory PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

theorem Presentation.compositional {E : Theory L} (e : Presentation E) :
    E ⊢ compositionalPreimage rho := by
  rcases e with rfl | rfl | rfl | rfl
  · exact rhoBox_proves_compositional marker
  · exact untyped_compositional_reg
  · exact NativeRankSource.raw_compositional marker
  · exact untyped_compositional

theorem Presentation.not_rigid {E : Theory L} (e : Presentation E) :
    ¬ E ⊢ rigiditySentence rho := by
  have nr : ¬ rigidityTheory ⊢ rigiditySentence rho :=
    rhoBox_not_proves_rigidity_of_test marker marker_std marker_noHit_unprovable
  rcases e with rfl | rfl | rfl | rfl
  · exact nr
  · exact untyped_not_rigid
  · exact fun h => nr ((NativeRankSource.same_theory _).mpr h)
  · exact untyped_not_rigid_ct

theorem Presentation.preserves {E : Theory L} (e : Presentation E)
    {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* E) :
    (expanded fun s => U (rho.eval s)).toStruc ⊧* E := by
  rcases e with rfl | rfl | rfl | rfl
  · exact (models_rigidityTheory _).mpr
      (NativeRankSource.raw_preserves ((models_rigidityTheory U).mp ct).1 marker)
  · exact untyped_preserves ct
  · exact (NativeRankSource.raw_preserves ct marker).1
  · exact untyped_preserves_ct ct

/-- Consequences of E, not just its atomic compositional clauses, are
closed under the fixed substitution of the preimage predicate for T. -/
theorem Presentation.interprets {E : Theory L} (e : Presentation E)
    (σ : Sentence L) (h : E ⊢ σ) : E ⊢ substT (preimageTruth rho) σ := by
  refine proveIn e.sub _ ?_
  intro W _ _ T _ hm
  apply (models_substT _ _ _).mpr
  rw [predOf_preimageTruth]
  exact sound! h (e.preserves hm)

theorem pa_fixesOffSentence : 𝗣𝗔 ⊢ fixesOffSentence rho := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simp [fixesOffSentence,models_iff,(Program.impl (V:=M) rho).spec.iff]
  exact fun s hs => rhoBox_fixes_nonsentence marker s hs

/-- Paper IV's existential conclusion. The same fixed program and
the same separating sentence serve all four presentations. -/
theorem idempotent_counterexample_all :
    ∃ ρ : Program, MainSpec ρ ∧ Primrec (fun n : ℕ => ρ.eval n) ∧
      ProvablyFunctional ρ.graph.val ∧ (∀ n : ℕ, Native.run ρ n = n) ∧
      (𝗣𝗔 ⊢ preservesSentenceCodes ρ) ∧ (𝗣𝗔 ⊢ Tags.idempotenceSentence ρ) ∧
      (𝗣𝗔 ⊢ fixesOffSentence ρ) ∧
      (∀ E : Theory L, Presentation E →
        (E ⊢ compositionalPreimage ρ) ∧ (¬ E ⊢ rigiditySentence ρ) ∧
        (∀ σ : Sentence L, E ⊢ σ → E ⊢ substT (preimageTruth ρ) σ) ∧
        ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (U : V → Prop),
          (expanded U).toStruc ⊧* E → (expanded fun s => U (ρ.eval s)).toStruc ⊧* E) ∧
      (∃ (V : Type) (_ : ORingStructure V) (_ : V ⊧ₘ* 𝗣𝗔) (_ : Countable V) (U : V → Prop),
        let S := fun s => U (ρ.eval s)
        (∀ E : Theory L, Presentation E →
          (expanded U).toStruc ⊧* E ∧ (expanded S).toStruc ⊧* E) ∧
        Simul.Reg U ∧ Simul.Reg S ∧
          ∃ e : V, Code.Sent e ∧ (∀ n : ℕ, (n:V) < e) ∧ U e ∧ ¬ S e) := by
  obtain ⟨pr,fixN,fixV,_,sent,idem,_,_,_,wit⟩ := rho_spec
  refine ⟨rho,rho_spec,pr.of_eq (Native.run_correct rho),provablyFunctional_program rho,
    fun n => (Native.run_correct rho n).trans (fixN n),sent,idem,pa_fixesOffSentence,
    fun _ e => ⟨e.compositional,e.not_rigid,e.interprets,fun _ _ _ _ => e.preserves⟩,?_⟩
  obtain ⟨V,ar,pa,co,U,ct,rg,ct',rg',e,hs,yes,no⟩ := wit
  letI : ORingStructure V := ar
  letI : V ⊧ₘ* 𝗣𝗔 := pa
  exact ⟨V,ar,pa,co,U,fun _ d => ⟨d.of_typed ct,d.of_typed ct'⟩,rg,rg',e,hs,
    changed_nonstandard rho (fixV V) U e yes no,yes,no⟩

end
end PropSnd.NumeralRule.NativeExpanded
