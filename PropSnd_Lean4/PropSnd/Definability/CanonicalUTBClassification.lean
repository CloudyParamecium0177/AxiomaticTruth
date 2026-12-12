import PropSnd.Definability.Cofinal
import PropSnd.Definability.USBToUTB
import PropSnd.Definability.CanonicalInstanceAgreement

/-! # Uniform truth in DEF expansions: assembly in the canonical coding -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Five
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- Compose the explicit least-template reading of USB with the explicit
reading of USB in DEF. This formula has no parameters and depends on neither
the model nor its DEF-expansion. -/
noncomputable def canonicalUTBFormula : Semisentence L2 1 :=
  substDD Cofinal.usbFormula readLeastTemplate

omit [M ⊧ₘ* 𝗣𝗔] in
theorem eval_canonicalUTBFormula (D : M → M → Prop) (s : M) :
    Semiformula.Eval (expanded2 D) ![s] Empty.elim canonicalUTBFormula ↔
      Semiformula.Eval
        (expanded2 (fun f a => Semiformula.Eval (expanded2 D) ![f, a] Empty.elim
          Cofinal.usbFormula)) ![s] Empty.elim readLeastTemplate := by
  exact eval_substDD D Cofinal.usbFormula readLeastTemplate ![s]

/-- The fixed parameter-free DEF definition satisfies every numeral UTB
instance on any PA model whose parameter-free definable elements are cofinal. -/
theorem cofinal_defines_canonicalUTB
    (D : M → M → Prop) (hD : IsDEF (standardCode M) D)
    (cof : ∀ a : M, ∃ b : M, DclEmpty b ∧ a < b) :
    CanonicalUTB (fun s => Semiformula.Eval (expanded2 D) ![s] Empty.elim canonicalUTBFormula) := by
  have h := (readLeastTemplate_iff_agreement _ (Cofinal.cofinal_defines_USB D hD cof)).mpr canonicalInstance_agreement
  intro φ x
  exact (eval_canonicalUTBFormula D _).trans (h φ x)

/-- Paper I, Theorem 1, in the same ordered semiring coding in both
directions. The existential on the left allows any finite tuple of
parameters; the sufficient direction in fact uses no parameters. -/
theorem allDEF_defineUTB_iff_cofinal :
    (∀ D : M → M → Prop, IsDEF (standardCode M) D →
        ∃ (k : ℕ) (θ : Semisentence L2 (k+1)) (params : Fin k → M),
          CanonicalUTB (fun y => Semiformula.Eval (expanded2 D) (y :> params) Empty.elim θ)) ↔
      ∀ a : M, ∃ b : M, DclEmpty b ∧ a < b := by
  refine ⟨cofinal_of_allDEF_defineUTB, ?_⟩
  intro cof D hD
  exact ⟨0, canonicalUTBFormula, ![], cofinal_defines_canonicalUTB D hD cof⟩

end PropSnd.Definability
