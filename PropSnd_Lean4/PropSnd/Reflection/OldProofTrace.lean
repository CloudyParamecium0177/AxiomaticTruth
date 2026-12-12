import PropSnd.Reflection.OldProofRules
import PropSnd.Hilbert.ArithmeticTruthTrace
import PropSnd.Hilbert.Outer

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Arithmetic PropSnd.Arithmetic.Object
open scoped LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic.Code (zeroEq)
set_option maxHeartbeats 1300000

variable {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

private noncomputable def guardCode (D : M → Prop) (t : M) (F : M → M) (i : M) : M := by
  classical
  exact if D i then F i else t

private instance (D : M → Prop) [hD : 𝚫₁.Definable (fun v : Fin 1 → M => D (v 0))]
    (t : M) (F : M → M) [hF : 𝚺₁-Function₁ F] :
    𝚺₁-Function₁ (guardCode D t F) := by
  apply HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 2 → M =>
      (D (v 1) ∧ v 0 = F (v 1)) ∨ (¬ D (v 1) ∧ v 0 = t))
  · have h : 𝚫₁.Definable (fun v : Fin 2 → M => D (v 1)) :=
      HierarchySymbol.Definable.retraction hD ![1]
    exact HierarchySymbol.Definable.or
      (HierarchySymbol.Definable.and (.of_deltaOne h) (HierarchySymbol.Definable.retraction hF ![0,1]))
      (HierarchySymbol.Definable.and (.of_deltaOne h.notDelta) (by definability))
  · intro v
    by_cases h : D (v 1) <;> simp [guardCode,h]

/-- Guarded induction for a possibly external property P read by T on
accepted codes. Only the *code* function and the test for acceptance are
arithmetically defined. We never apply PA induction to P or to T.
The witness t fills nonaccepted entries with one true code. -/
theorem guarded_strong_truth_trace {T : M → Prop} (ind : ThetaInduction T)
    {t : M} (top : T t) {D : M → Prop} [𝚫₁.Definable (fun v : Fin 1 → M => D (v 0))]
    (F : M → M) [𝚺₁-Function₁ F] {P : M → Prop}
    (read : ∀ i, D i → (T (F i) ↔ P i))
    (progress : ∀ i, D i → (∀ j < i, D j → P j) → P i)
    {d : M} (hd : D d) : P d := by
  classical
  obtain ⟨p,pl,pn⟩ := sigmaOne_skolem_vec
    (R := fun i y : M => y = guardCode D t F i)
    (l := d+1) (by
      have hh : 𝚺₁-Function₁ (guardCode D t F) := inferInstance
      exact HierarchySymbol.Definable.retraction hh (![1,0] : Fin 2 → Fin 2)) (fun _ _ => ⟨_,rfl⟩)
  have hr (i : M) (hi : i < d+1) :
      T (nth p i) ↔ (D i → P i) := by
    rw [pn i hi]
    by_cases h : D i
    · simpa [guardCode,h] using read i h
    · simp [guardCode,h,top]
  have ht := strong_truth_trace ind p (by
    intro i hi ih
    rw [pl] at hi
    exact (hr i hi).mpr fun hp =>
      progress i hp (fun k hk => (hr k (lt_trans hk hi)).mp (ih k hk)))
  exact (hr d (by simp)).mp (ht d (by rw [pl]; simp)) hd

/-- Concrete sequent soundness for any Δ₁ accepted-code predicate with
the stated forward unfolding. X need not itself be a theory or have a
standard arithmetical definition. The only logical requirements on G
concern legal sequent codes. -/
theorem derivation_readout_of_step {T : M → Prop} {R : M → M → Prop}
    (ind : ThetaInduction T) {t : M} (top : T t)
    {X D : M → Prop} [𝚫₁.Definable (fun v : Fin 1 → M => D (v 0))]
    (laws : LogicalReadout R)
    (leaf : ∀ p, IsFormula ℒₒᵣ p → X p → ∀ e, R p e)
    (step : ∀ {i}, D i → RuleStep X D i)
    (G : M → M) [𝚺₁-Function₁ G]
    (gTruth : ∀ s, IsFormulaSet ℒₒᵣ s → (T (G s) ↔ ∀ e, SeqSat R s e))
    {d : M} (hd : D d) :
    ∀ e, SeqSat R (fstIdx d) e := by
  haveI : 𝚺₁-Function₁ (fun i : M => G (fstIdx i)) := by definability
  exact guarded_strong_truth_trace ind top (D := D) (fun i => G (fstIdx i))
    (P := fun i => ∀ e, SeqSat R (fstIdx i) e)
    (fun _ h => gTruth _ (step h).1)
    (fun _ h => readout_progress_of_step laws leaf step h) hd

/-- Singletons are read at every internal assignment. No standardness,
regularity or closedness of p is used. -/
theorem singleton_readout_of_step {T : M → Prop} {R : M → M → Prop}
    (ind : ThetaInduction T) {t : M} (top : T t)
    {X D : M → Prop} [𝚫₁.Definable (fun v : Fin 1 → M => D (v 0))]
    (laws : LogicalReadout R)
    (leaf : ∀ p, IsFormula ℒₒᵣ p → X p → ∀ e, R p e)
    (step : ∀ {i}, D i → RuleStep X D i)
    (G : M → M) [𝚺₁-Function₁ G]
    (gTruth : ∀ s, IsFormulaSet ℒₒᵣ s → (T (G s) ↔ ∀ e, SeqSat R s e))
    {p : M} (proof : ∃ d, fstIdx d = {p} ∧ D d) :
    ∀ e, R p e := by
  obtain ⟨d,hseq,hd⟩ := proof
  intro e
  have h := derivation_readout_of_step ind top laws leaf step G gTruth hd e
  rw [hseq] at h
  obtain ⟨q,hq,ht⟩ := h
  have eq : q = p := by simpa using hq
  exact eq ▸ ht

theorem theta_of_CT0 {T : M → Prop} (ct : (expanded T).toStruc ⊧* CT0) : ThetaInduction T :=
  thetaInduction_of_modelsRaw (ct.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩))

variable {A : Theory ℒₒᵣ} [A.Δ₁]

/-- Original Δ₁-theory readout, recovered by unfolding the source checker. -/
theorem derivation_valid_of_sequent_sentence {T : M → Prop} {R : M → M → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (top : T zeroEq)
    (laws : RuleReadout R A) (G : M → M) [𝚺₁-Function₁ G]
    (gTruth : ∀ s, IsFormulaSet ℒₒᵣ s → (T (G s) ↔ ∀ e, SeqSat R s e))
    {d : M} (hd : A.Derivation d) :
    ∀ e, SeqSat R (fstIdx d) e :=
  derivation_readout_of_step (theta_of_CT0 ct) top (D := A.Derivation)
    (X := fun p => p ∈ A.Δ₁Class) laws.toLogicalReadout
    (fun p _ => laws.axiomTrue p) (fun h => foundation_step h) G gTruth hd

theorem provable_readout_of_sequent_sentence {T : M → Prop} {R : M → M → Prop}
    (ct : (expanded T).toStruc ⊧* CT0) (top : T zeroEq)
    (laws : RuleReadout R A) (G : M → M) [𝚺₁-Function₁ G]
    (gTruth : ∀ s, IsFormulaSet ℒₒᵣ s → (T (G s) ↔ ∀ e, SeqSat R s e))
    {p : M} (proof : A.Provable p) :
    ∀ e, R p e :=
  singleton_readout_of_step (theta_of_CT0 ct) top (D := A.Derivation)
    (X := fun p => p ∈ A.Δ₁Class) laws.toLogicalReadout
    (fun p _ => laws.axiomTrue p) (fun h => foundation_step h) G gTruth proof

end PropSnd.Reflection.OldKernel
