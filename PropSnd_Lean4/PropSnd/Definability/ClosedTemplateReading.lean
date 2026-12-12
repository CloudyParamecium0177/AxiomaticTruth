import PropSnd.Definability.CanonicalTermValue
import PropSnd.Definability.CanonicalInstanceAgreement
import PropSnd.Definability.Cofinal

/-! # The all-closed-term template reading, in the canonical syntax -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Five
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- The arity test excludes all bound slots; the fixed-point guard excludes
the separate alphabet of free-variable names. -/
def CanonicalClosedTerm (t : M) : Prop :=
  IsSemiterm ℒₒᵣ 0 t ∧ termShift ℒₒᵣ t = t

noncomputable def canonicalClosedTermFormula : Semisentence ℒₒᵣ 1 :=
  “t. !(isSemiterm ℒₒᵣ).sigma 0 t ∧ !(termShiftGraph ℒₒᵣ) t t”

theorem canonicalClosedTermFormula_spec (t : M) :
    Semiformula.Evalbm M ![t] canonicalClosedTermFormula ↔ CanonicalClosedTerm t := by
  simp [canonicalClosedTermFormula, CanonicalClosedTerm, Eq.comm]

theorem canonicalClosedTerm_successorNumeral (x : M) : CanonicalClosedTerm (successorNumeral x) := by
  refine ⟨successorNumeral_closed x, ?_⟩
  haveI : 𝚺₁-Function₁ (successorNumeral : M → M) := succNum_defined.to_definable
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    simp [Bootstrapping.Arithmetic.zero, Bootstrapping.Arithmetic.qqFunc_absolute,
      qqFuncN_eq_qqFunc]
  case succ x ih =>
    rw [successorNumeral_succ, Bootstrapping.Arithmetic.qqAdd, termShift_func (L := ℒₒᵣ)
      (by simp) (by simp [(successorNumeral_closed x).isUTerm]; exact (Bootstrapping.Arithmetic.one_semiterm (n := 0)).isUTerm)]
    simp [ih, (successorNumeral_closed x).isUTerm, Bootstrapping.Arithmetic.one,
      Bootstrapping.Arithmetic.qqFunc_absolute, qqFuncN_eq_qqFunc]

noncomputable def closedPresentation : Semisentence ℒₒᵣ 2 :=
  “s f. !canonicalUnaryFormula f ∧ ∃ t, !canonicalClosedTermFormula t ∧ !(substs1Graph ℒₒᵣ) s t f”

def ClosedPresents (s f : M) : Prop :=
  CanonicalUnary f ∧ ∃ t : M, CanonicalClosedTerm t ∧ s = substs1 ℒₒᵣ t f

theorem closedPresentation_spec (s f : M) :
    Semiformula.Evalbm M ![s,f] closedPresentation ↔ ClosedPresents s f := by
  simp [closedPresentation, ClosedPresents, canonicalUnaryFormula_spec,
    canonicalClosedTermFormula_spec, Matrix.comp_vecCons', Matrix.constant_eq_singleton]

private def before : Semisentence ℒₒᵣ 2 := “i j. i < j”

/-- An input which admits no well-formed presentation is rejected. The least
template is selected before the term whose value is passed to USB. -/
noncomputable def readLeastClosedTemplate : Semisentence L2 1 :=
  “s. ∃ f, !(lift2 closedPresentation) s f ∧
    (∀ e, !(lift2 before) e f → ¬ !(lift2 closedPresentation) s e) ∧
    ∃ t x, !(lift2 canonicalClosedTermFormula) t ∧ !(lift2 (substs1Graph ℒₒᵣ).val) s t f ∧
      !(lift2 CanonicalTermValue.valueGraph.val) x t 0 0 ∧ !dr f x”

theorem readLeastClosedTemplate_spec (S : M → M → Prop) (s : M) :
    Semiformula.Eval (expanded2 S) ![s] Empty.elim readLeastClosedTemplate ↔
       ∃ f : M, ClosedPresents s f ∧ (∀ e : M, e < f → ¬ ClosedPresents s e) ∧
         ∃ t : M, CanonicalClosedTerm t ∧ s = substs1 ℒₒᵣ t f ∧ S f (CanonicalTermValue.value 0 0 t) := by
  simp [readLeastClosedTemplate, before, closedPresentation_spec, canonicalClosedTermFormula_spec,
    Matrix.comp_vecCons', Matrix.constant_eq_singleton, Semiterm.Operator.val]
  rfl

/-- Agreement demanded of arbitrary legal closed-term presentations. -/
def ClosedInstanceAgreement (M : Type*) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] : Prop :=
  ∀ (φ ψ : Semisentence ℒₒᵣ 1) (t u : M), CanonicalClosedTerm t → CanonicalClosedTerm u →
    substs1 ℒₒᵣ t (standardCode M φ) = substs1 ℒₒᵣ u (standardCode M ψ) →
    (Semiformula.Evalbm M ![CanonicalTermValue.value 0 0 t] φ ↔
      Semiformula.Evalbm M ![CanonicalTermValue.value 0 0 u] ψ)

theorem readLeastClosedTemplate_correct_of_agreement (S : M → M → Prop)
    (usb : UniformSatisfaction (standardCode M) S) (agree : ClosedInstanceAgreement M)
    (φ : Semisentence ℒₒᵣ 1) (t : M) (ht : CanonicalClosedTerm t) :
    Semiformula.Eval (expanded2 S) ![substs1 ℒₒᵣ t (standardCode M φ)] Empty.elim readLeastClosedTemplate ↔
    Semiformula.Evalbm M ![CanonicalTermValue.value 0 0 t] φ := by
  let s : M := substs1 ℒₒᵣ t (standardCode M φ)
  change Semiformula.Eval (expanded2 S) ![s] Empty.elim readLeastClosedTemplate ↔ _
  rw [readLeastClosedTemplate_spec]
  have h : ClosedPresents s (standardCode M φ) := ⟨canonicalUnary_standardCode φ, t, ht, rfl⟩
  obtain ⟨n, hn, hmin⟩ := standard_minimum_of_standard_witness (ClosedPresents s) ⟨Encodable.encode φ, h⟩
  obtain ⟨ψ, hc⟩ := canonicalUnary_decodeNat hn.1
  have hψ : ClosedPresents s (standardCode M ψ) := hc ▸ hn
  have least (e : M) (he : e < standardCode M ψ) : ¬ ClosedPresents s e := by
    rw [hc] at he
    exact fun hyp => (not_le_of_gt he) (hmin e hyp)
  constructor
  · rintro ⟨f, hf, minf, u, hu, eqn, hS⟩
    have eqf : f = standardCode M ψ := le_antisymm
      (le_of_not_gt (fun lt => minf _ lt hψ))
      (le_of_not_gt (fun lt => least _ lt hf))
    subst f
    exact (agree φ ψ t u ht hu eqn).mpr ((usb ψ _).mp hS)
  · intro hx
    obtain ⟨u, hu, eqn⟩ := hψ.2
    exact ⟨_, hψ, least, u, hu, eqn, (usb ψ _).mpr ((agree φ ψ t u ht hu eqn).mp hx)⟩

/-- Numeral uniform truth is exactly the promised instance of the more
general term presentation; neither the formula nor its soundness
requires a truth induction scheme in the expanded language. -/
theorem readLeastClosedTemplate_UTB_of_agreement (S : M → M → Prop)
    (usb : UniformSatisfaction (standardCode M) S) (agree : ClosedInstanceAgreement M) :
    CanonicalUTB (fun s => Semiformula.Eval (expanded2 S) ![s] Empty.elim readLeastClosedTemplate) := by
  intro φ x
  simpa only [canonicalInstance, CanonicalTermValue.value_successorNumeral] using
    readLeastClosedTemplate_correct_of_agreement S usb agree φ (successorNumeral x)
      (canonicalClosedTerm_successorNumeral x)

theorem canonicalClosedInstance_agreement : ClosedInstanceAgreement M :=
  fun φ ψ _ _ ht hs eqn => closedTermInstance_agreement φ ψ ht.1 hs.1 eqn

theorem readLeastClosedTemplate_correct (S : M → M → Prop)
    (usb : UniformSatisfaction (standardCode M) S)
    (φ : Semisentence ℒₒᵣ 1) (t : M) (ht : CanonicalClosedTerm t) :
    Semiformula.Eval (expanded2 S) ![substs1 ℒₒᵣ t (standardCode M φ)] Empty.elim readLeastClosedTemplate ↔
    Semiformula.Evalbm M ![CanonicalTermValue.value 0 0 t] φ :=
  readLeastClosedTemplate_correct_of_agreement S usb canonicalClosedInstance_agreement φ t ht

/-- Paper I §5, the reading that searches for arbitrary closed terms,
composed with the fixed USB definition in DEF. -/
noncomputable def canonicalClosedTruthFormula : Semisentence L2 1 :=
  substDD Cofinal.usbFormula readLeastClosedTemplate

theorem cofinal_defines_canonicalClosedTruth (D : M → M → Prop)
    (hD : IsDEF (standardCode M) D) (cof : ∀ a : M, ∃ b : M, DclEmpty b ∧ a < b)
    (φ : Semisentence ℒₒᵣ 1) (t : M) (ht : CanonicalClosedTerm t) :
    Semiformula.Eval (expanded2 D) ![substs1 ℒₒᵣ t (standardCode M φ)] Empty.elim canonicalClosedTruthFormula ↔
    Semiformula.Evalbm M ![CanonicalTermValue.value 0 0 t] φ :=
  (eval_substDD D Cofinal.usbFormula readLeastClosedTemplate _).trans
    (readLeastClosedTemplate_correct _ (Cofinal.cofinal_defines_USB D hD cof) φ t ht)

end PropSnd.Definability
