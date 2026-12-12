import PropSnd.Definability.Minimal
import PropSnd.Definability.UniformTruth
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Coding

/-! # The negative classification with the same syntax for DEF and UTB
Foundation represents arithmetic in the ordered semiring language. Here the
definitional expansion of S(t) is t+1, including at the first step on 0. -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Five
open LO.FirstOrder.Arithmetic.Bootstrapping (substs1 substs1Graph IsSemiterm IsSemiformula)
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (qqAdd qqAddGraph)

private def numBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “y. y = ↑Bootstrapping.Arithmetic.zero”
  succ := .mkSigma “y t n. !qqAddGraph y t ↑Bootstrapping.Arithmetic.one”

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

private noncomputable def buildNum : PR.Construction M numBlueprint where
  zero := fun _ => Bootstrapping.Arithmetic.zero
  succ := fun _ _ t => qqAdd t (Bootstrapping.Arithmetic.one : M)
  zero_defined := .mk fun v => by simp [numBlueprint, numeral_eq_natCast]
  succ_defined := .mk fun v => by simp [numBlueprint, numeral_eq_natCast, qqAdd]

noncomputable def successorNumeral (z : M) : M := buildNum.result ![] z

@[simp] theorem successorNumeral_zero : successorNumeral (0 : M) = Bootstrapping.Arithmetic.zero := by
  simp [successorNumeral, buildNum]

@[simp] theorem successorNumeral_succ (a : M) :
    successorNumeral (a+1) = qqAdd (successorNumeral a) (Bootstrapping.Arithmetic.one : M) := by
  simp [successorNumeral, buildNum]

def succNumGraph : 𝚺₁.Semisentence 2 := numBlueprint.resultDef

instance succNum_defined : 𝚺₁-Function₁ (successorNumeral : M → M) via succNumGraph := .mk
  fun v => by simp [buildNum.result_defined_iff, succNumGraph]; rfl

theorem successorNumeral_closed (a : M) : IsSemiterm ℒₒᵣ 0 (successorNumeral a) := by
  haveI : 𝚺₁-Function₁ (successorNumeral : M → M) := succNum_defined.to_definable
  induction a using paInd
  · definability
  case z => simp
  case step a ih => simp [qqAdd, ih]

noncomputable def canonicalInstance (u x : M) : M := substs1 ℒₒᵣ (successorNumeral x) u

/-- The output code, the input formula, and the value to be named. -/
noncomputable def instanceGraph : Semisentence ℒₒᵣ 3 :=
  “y u x. ∃ t, !succNumGraph t x ∧ !(substs1Graph ℒₒᵣ) y t u”

theorem canonicalInstance_graph (y u x : M) :
    Semiformula.Evalbm M ![y,u,x] instanceGraph ↔ y = canonicalInstance u x := by
  simp [instanceGraph, canonicalInstance]

theorem canonicalInstance_arityZero (φ : Semisentence ℒₒᵣ 1) (x : M) :
    IsSemiformula ℒₒᵣ 0 (canonicalInstance (standardCode M φ) x) := by
  apply IsSemiformula.substs1 (successorNumeral_closed x)
  simpa only [standardCode, Sentence.quote_eq_encode] using
    (Sentence.quote_isSemiformul₁ (V := M) φ)

/-- PA proves existence and uniqueness of the output for all numerical
inputs, including values coding ill-formed formulas. -/
noncomputable def instanceTotal : Sentence ℒₒᵣ :=
  “∀ u x, ∃ y, !instanceGraph y u x ∧ ∀ y', !instanceGraph y' u x → y' = y”

theorem pa_instanceTotal : 𝗣𝗔 ⊢ instanceTotal := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro W _ _
  have evalGraph (v : Fin 3 → W) :
      Semiformula.Evalbm W v instanceGraph ↔ v 0 = canonicalInstance (v 1) (v 2) := by
    have hv : ![v 0, v 1, v 2] = v := by funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    simpa only [hv] using canonicalInstance_graph (v 0) (v 1) (v 2)
  simp [instanceTotal, models_iff, evalGraph]

def CanonicalUTB (T : M → Prop) : Prop :=
  ∀ (φ : Semisentence ℒₒᵣ 1) (x : M),
    T (canonicalInstance (standardCode M φ) x) ↔ Semiformula.Evalbm M ![x] φ

/-- A formula of the binary DEF language, using the identical parameter slots
as the proposed unary truth definition. No correctness of D is required. -/
noncomputable def readCanonical {k : ℕ} (θ : Semisentence L2 (k+1)) :
    Semisentence L2 (k+2) :=
  substS SofD (readGraph instanceGraph (substD DofS θ))

theorem readCanonical_eval (D : M → M → Prop) {k : ℕ}
    (θ : Semisentence L2 (k+1)) (p : Fin k → M) (u x : M) :
    Semiformula.Eval (expanded2 D) (u :> x :> p) Empty.elim (readCanonical θ) ↔
      Semiformula.Eval (expanded2 D) (canonicalInstance u x :> p) Empty.elim θ := by
  rw [readCanonical, eval_substS, eval_readGraph canonicalInstance_graph, eval_substD,
    relOf_DofS_SofD]

/-- Paper I, §5, the unary-to-binary direction inside the same expansion.
The single syntactic transformation works for every model, θ and tuple p. -/
theorem usb_of_canonicalUTB (D : M → M → Prop) {k : ℕ}
    (θ : Semisentence L2 (k+1)) (p : Fin k → M)
    (truth : CanonicalUTB (fun y => Semiformula.Eval (expanded2 D) (y :> p) Empty.elim θ)) :
    UniformSatisfaction (standardCode M) (fun u x =>
      Semiformula.Eval (expanded2 D) (u :> x :> p) Empty.elim (readCanonical θ)) := by
  intro φ x
  exact (readCanonical_eval D θ p (standardCode M φ) x).trans (truth φ x)

/-- The bounded-dcl implication of the classification, with binary D and
unary T in the same semiring Gödel numbering and with finite parameters.
In the source expansion there is a parameter-free graph converting each
proposed definition of UTB into one of USB. -/
theorem existsDEF_noUTB {c : M} (bound : ∀ x : M, DclEmpty x → x ≤ c) :
    ∃ D : M → M → Prop, IsDEF (standardCode M) D ∧
      ∀ (k : ℕ) (θ : Semisentence L2 (k+1)) (params : Fin k → M),
        ¬ CanonicalUTB (fun y => Semiformula.Eval (expanded2 D) (y :> params) Empty.elim θ) := by
  obtain ⟨D, hD, noUSB⟩ := existsDEF_noUSB bound
  exact ⟨D, hD, fun k θ p utb => noUSB k (readCanonical θ) p (usb_of_canonicalUTB D θ p utb)⟩

/-- The necessity direction of Paper I, Theorem 1, in the ordered semiring
presentation of arithmetic. The defining formula may use any finite number
of parameters from this same expansion. -/
theorem cofinal_of_allDEF_defineUTB
    (h : ∀ D : M → M → Prop, IsDEF (standardCode M) D →
        ∃ (k : ℕ) (θ : Semisentence L2 (k+1)) (params : Fin k → M),
          CanonicalUTB (fun y => Semiformula.Eval (expanded2 D) (y :> params) Empty.elim θ)) :
    ∀ a : M, ∃ b : M, DclEmpty b ∧ a < b := by
  intro a
  by_contra bad
  have bounded (b : M) (hb : DclEmpty b) : b ≤ a :=
    le_of_not_gt (fun hab => bad ⟨b, hb, hab⟩)
  obtain ⟨D, defD, no⟩ := existsDEF_noUTB bounded
  obtain ⟨k, θ, params, utb⟩ := h D defD
  exact no k θ params utb

end PropSnd.Definability
