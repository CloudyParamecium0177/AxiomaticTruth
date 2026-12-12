import PropSnd.Definability.CanonicalTruth
import PropSnd.Definability.CanonicalUnary
import PropSnd.Definability.StandardMinimum

namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Five
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

noncomputable def templatePresentation : Semisentence ℒₒᵣ 2 :=
  “s f. !canonicalUnaryFormula f ∧ ∃ x, !instanceGraph s f x”

def Presents (s f : M) : Prop := CanonicalUnary f ∧ ∃ x : M, s = canonicalInstance f x

theorem templatePresentation_spec (s f : M) :
    Semiformula.Evalbm M ![s,f] templatePresentation ↔ Presents s f := by
  simp [templatePresentation, Presents, canonicalUnaryFormula_spec, canonicalInstance_graph,
    Matrix.comp_vecCons', Matrix.constant_eq_singleton]

private def before : Semisentence ℒₒᵣ 2 := “i j. i < j”

/-- A single formula in the binary satisfaction language. Only presentations
by successor numerals are searched here: this suffices for numeral UTB. -/
noncomputable def readLeastTemplate : Semisentence L2 1 :=
  “s. ∃ f, !(lift2 templatePresentation) s f ∧
     (∀ e, !(lift2 before) e f → ¬ !(lift2 templatePresentation) s e) ∧
     ∃ x, !(lift2 instanceGraph) s f x ∧ !dr f x”

theorem readLeastTemplate_spec (S : M → M → Prop) (s : M) :
    Semiformula.Eval (expanded2 S) ![s] Empty.elim readLeastTemplate ↔
       ∃ f, Presents s f ∧ (∀ e : M, e < f → ¬ Presents s e) ∧
         ∃ x, s = canonicalInstance f x ∧ S f x := by
  simp [readLeastTemplate, before, templatePresentation_spec, canonicalInstance_graph,
    Matrix.comp_vecCons', Matrix.constant_eq_singleton]

/-- A least presentation of any standard-template instance exists and has a
genuinely standard template; no correctness of S or truth induction is used. -/
theorem leastPresentation_standard (φ : Semisentence ℒₒᵣ 1) (x : M) :
    let s := canonicalInstance (standardCode M φ) x
    ∃ ψ : Semisentence ℒₒᵣ 1, Presents s (standardCode M ψ) ∧
      ∀ e : M, e < standardCode M ψ → ¬ Presents s e := by
  dsimp only
  let s := canonicalInstance (standardCode M φ) x
  have h : Presents s (standardCode M φ) := ⟨canonicalUnary_standardCode φ, x, rfl⟩
  obtain ⟨n, hn, least⟩ := standard_minimum_of_standard_witness (Presents s)
    ⟨Encodable.encode φ, h⟩
  obtain ⟨ψ, eqn⟩ := canonicalUnary_decodeNat hn.1
  refine ⟨ψ, eqn ▸ hn, ?_⟩
  intro e lt he
  rw [eqn] at lt
  exact (not_le_of_gt lt) (least e he)

/-- The precise remaining arithmetic syntax lemma; stated separately rather
than assumed as part of the definition of either uniform scheme. -/
def InstanceAgreement (M : Type*) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] : Prop :=
  ∀ (φ ψ : Semisentence ℒₒᵣ 1) (x y : M),
    canonicalInstance (standardCode M φ) x = canonicalInstance (standardCode M ψ) y →
    (Semiformula.Evalbm M ![x] φ ↔ Semiformula.Evalbm M ![y] ψ)

/-- Exact reduction, not an unconditional USB-to-UTB theorem. Any UTB on this
numbering already entails collision agreement; conversely agreement suffices
for this particular, explicit parameter-free definition in the USB expansion. -/
theorem readLeastTemplate_iff_agreement (S : M → M → Prop)
    (usb : UniformSatisfaction (standardCode M) S) :
    CanonicalUTB (fun s => Semiformula.Eval (expanded2 S) ![s] Empty.elim readLeastTemplate) ↔
    InstanceAgreement M := by
  constructor
  · intro h φ ψ x y eqn
    exact (h φ x).symm.trans (eqn ▸ h ψ y)
  · intro h φ x
    let s := canonicalInstance (standardCode M φ) x
    obtain ⟨ψ, pres, least⟩ := leastPresentation_standard φ x
    change Semiformula.Eval (expanded2 S) ![s] Empty.elim readLeastTemplate ↔ _
    rw [readLeastTemplate_spec]
    constructor
    · rintro ⟨f, hf, minf, y, hy, hS⟩
      have eqf : f = standardCode M ψ := le_antisymm
        (le_of_not_gt (fun lt => minf _ lt pres))
        (le_of_not_gt (fun lt => least _ lt hf))
      subst f
      exact (h φ ψ x y hy).mpr ((usb ψ y).mp hS)
    · intro hx
      obtain ⟨y, hy⟩ := pres.2
      exact ⟨_, pres, least, y, hy, (usb ψ y).mpr ((h φ ψ x y hy).mp hx)⟩

end PropSnd.Definability
