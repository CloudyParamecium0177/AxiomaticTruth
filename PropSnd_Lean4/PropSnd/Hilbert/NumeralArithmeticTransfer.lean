import PropSnd.Witness.EraseVacuousObject

/-! Arithmetic consequences of full typed numeral CT₀ pass to the exact
untyped numeral theory in Theorem 1, without assigning any truth value to
ill-formed codes in the source model. -/
namespace PropSnd.Hilbert.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open Code
open private models_single from PropSnd.Witness.Interpretation

private theorem trimClauses {W : Type} [ORingStructure W] [W ⊧ₘ* 𝗣𝗔]
    {T : W → Prop} (cl : Clauses T) : Clauses (Ts T) where
  atom l r hl hr := by
    have he : Sent (eqn l r) := by intro x w; simp [hl x w,hr x w]
    simpa only [Ts, he, true_and] using cl.atom l r hl hr
  neg := cl.boolean.ts.neg
  and := cl.boolean.ts.and
  allQ v p hp := by
    simp [Ts, hp, cl.allQ v p hp, sentInstance hp]

/-- Transfer for **all** arithmetic sentences, using the restricted
predicate only in the constructed model, not in the source assumptions. -/
theorem CSnd_proves_arithmetic_of_CT0 (σ : Sentence ℒₒᵣ) (h : CT0 ⊢ lift σ) :
    CSnd ⊢ lift σ := by
  apply proveIn Cbase_sub_CSnd
  intro W _ _ T cl hm
  have hSnd := (models_sndH T).mp (hm.models_set (Or.inr (Set.mem_singleton _)))
  have hM : (expanded (Ts T)).toStruc ⊧* CTSnd := by
    letI := expanded (Ts T)
    exact
      ModelsTheory.add_iff.mpr
      ⟨models_CTminus_old.mpr ⟨trimClauses cl,fun _ ht => ht.1⟩,
        models_single (M := W) ((models_sndH (Ts T)).mpr (fun f hf hp => ⟨hf,hSnd f hf hp⟩))⟩
  have hC : (expanded (Ts T)).toStruc ⊧ lift σ := by
    letI := expanded (Ts T)
    exact models_of_provable (M := W) hM (CTSnd_equiv_CT0.symm.le.pbl h)
  exact (models_lift T σ).mpr ((models_lift (Ts T) σ).mp hC)

/-- The same arithmetic conclusion under nonvacuous clauses is provided by
the separately verified vacuity-erasure interpretation. -/
theorem CSndNV_proves_arithmetic_of_CT0 (σ : Sentence ℒₒᵣ) (h : CT0 ⊢ lift σ) :
    CSndNV ⊢ lift σ := EraseVacuous.arithmeticTransfer σ h

end PropSnd.Hilbert.Object
