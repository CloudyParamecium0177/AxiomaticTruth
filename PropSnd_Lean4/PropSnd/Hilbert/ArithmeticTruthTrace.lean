import PropSnd.Hilbert.Object

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert.Object
open Code

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The actual theta-instance of bounded truth induction gives strong truth
induction on an arbitrary internally coded sequence. Invalid codes in the
sequence are allowed: the result concerns the original predicate. -/
theorem strong_truth_trace {T : V → Prop} (ind : ThetaInduction T) (p : V)
    (step : ∀ i < len p, (∀ j < i, T (nth p j)) → T (nth p i)) :
    ∀ i < len p, T (nth p i) := by
  obtain ⟨c,d,tab⟩ := beta_table p p (fun i _ => nth_le p i)
  have all := ind c d (len p) p
    (by rw [thetaB_holds]; intro i hi; simp at hi)
    (by
      intro k hk
      rw [thetaB_holds] at hk ⊢
      intro i hi im e _ he
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | rfl
      · exact hk i hlt im e (by rw [entry_unique he (tab i im)]; exact lt_succ_iff_le.mpr (nth_le p i)) he
      · rw [entry_unique he (tab i im)]
        exact step i im fun j hj =>
          hk j hj (lt_trans hj im) _ (lt_succ_iff_le.mpr (nth_le p j)) (tab j (lt_trans hj im)))
  intro i hi
  exact (thetaB_holds T c d (len p) p (len p)).mp (all (len p))
    i hi hi _ (lt_succ_iff_le.mpr (nth_le p i)) (tab i hi)

/-- This strong trace really follows in arbitrary models of the paper's
4.24 CT₀, independently of its first-order reflection theorem. -/
theorem CT0_models_strong_truth_trace {T : V → Prop} (hm : (expanded T).toStruc ⊧* CT0)
    (p : V) (step : ∀ i < len p, (∀ j < i, T (nth p j)) → T (nth p i)) :
    ∀ i < len p, T (nth p i) := by
  letI := expanded T
  have hθ : (expanded T).toStruc ⊧ inductionSentenceRaw thetaB :=
    hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)
  exact strong_truth_trace (T := T) (thetaInduction_of_modelsRaw (T := T) hθ) p step

end PropSnd.Hilbert
