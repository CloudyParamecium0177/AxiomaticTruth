import PropSnd.NumeralRule.NativeExpandedFull

/-! Removing the optional sentence-domain convention in Paper IV.
Truth of nonsentences is left unrestricted. All transfers of bounded
induction are for the raw predicate, including those inputs. -/
namespace PropSnd.NumeralRule.NativeExpanded
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PositiveHistory PropSnd.Witness Code
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {U T : V → Prop}

/-- The actual precomposition, not its restriction to sentences. -/
theorem untyped_preserves_ct (h : (expanded U).toStruc ⊧* untypedCT0) :
    (expanded fun s => U (rho.eval s)).toStruc ⊧* untypedCT0 :=
  untyped_preserves_test marker h

theorem untyped_preserves (h : (expanded U).toStruc ⊧* untypedTheory) :
    (expanded fun s => U (rho.eval s)).toStruc ⊧* untypedTheory := by
  have hct := untyped_preserves_ct (untyped_reg_model.mp h).1
  exact untyped_reg_model.mpr ⟨hct,untyped_reg hct⟩

theorem untyped_compositional : untypedCT0 ⊢ compositionalPreimage rho := by
  refine proveIn Set.subset_union_left _ ?_
  intro W _ _ T _ hT
  apply (models_substT _ _ _).mpr
  rw [predOf_preimageTruth]
  have h := untyped_preserves_ct hT
  exact ⟨h.models_set (Or.inl (Or.inr (Set.mem_singleton _))),models_regSentence.mpr (untyped_reg h)⟩

theorem untyped_compositional_reg : untypedTheory ⊢ compositionalPreimage rho :=
  Entailment.weakerThan_iff.mp (Entailment.Axiomatized.le_of_subset
    (show untypedCT0 ⊆ untypedTheory from Set.subset_union_left)) untyped_compositional

theorem untyped_not_rigid : ¬ untypedTheory ⊢ rigiditySentence rho := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,nr,_,_⟩ := rho_spec
  apply nr
  refine proveIn (Cbase_sub_CT0.trans Set.subset_union_left) _ ?_
  intro W _ _ T _ hT
  exact sound! h (untyped_of_typed (models_rigidityTheory T |>.mp hT).1)

theorem untyped_not_rigid_ct : ¬ untypedCT0 ⊢ rigiditySentence rho :=
  fun h => untyped_not_rigid (Entailment.weakerThan_iff.mp (Entailment.Axiomatized.le_of_subset
    (show untypedCT0 ⊆ untypedTheory from Set.subset_union_left)) h)

end
end PropSnd.NumeralRule.NativeExpanded
