import PropSnd.Reflection.OldProofTrace

namespace PropSnd.PublicExamples
open LO LO.FirstOrder LO.FirstOrder.Arithmetic

open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Arithmetic PropSnd.Arithmetic.Object
open PropSnd.Reflection.OldKernel
open scoped LO.FirstOrder.Arithmetic
variable {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- Only the previous index is queried, and only when accepted, if
the progress proof only requires that one reading. -/
theorem truth_for_accepted_indices {T : M → Prop} (ind : ThetaInduction T)
    {t : M} (top : T t) {D : M → Prop} [𝚫₁.Definable (fun v : Fin 1 → M => D (v 0))]
    (F : M → M) [𝚺₁-Function₁ F]
    (progress : ∀ i, D i → (∀ j, j+1=i → D j → T (F j)) → T (F i))
    {d : M} (hd : D d) : T (F d) := by
  refine guarded_strong_truth_trace ind top (D := D) F (P := fun x => T (F x))
    (fun _ _ => Iff.rfl) ?_ hd
  intro i hi ih
  exact progress i hi (fun j hj => ih j (hj ▸ lt_add_one j))

#print axioms PropSnd.Reflection.OldKernel.singleton_readout_of_step

#print axioms truth_for_accepted_indices
end PropSnd.PublicExamples
