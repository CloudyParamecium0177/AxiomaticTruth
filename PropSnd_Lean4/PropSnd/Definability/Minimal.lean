import PropSnd.Definability.Obstruction
import PropSnd.Five.Binary

/-! # A DEF expansion when the parameter-free definable elements are bounded -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Five

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- A parameter-free, standard arithmetic formula singles out this element. -/
def Defines (φ : Semisentence ℒₒᵣ 1) (b : M) : Prop :=
  ∀ x : M, Semiformula.Evalbm M ![x] φ ↔ x = b

def DclEmpty (b : M) : Prop := ∃ φ, Defines φ b

/-- Exact model condition for DEF⁻. Only standard formulas are mentioned. -/
def IsDEF (q : Semisentence ℒₒᵣ 1 → M) (D : M → M → Prop) : Prop :=
  ∀ φ b, D (q φ) b ↔ Defines φ b

/-- Foundation's standard arithmetic formula code is included into the model
via the standard cut. -/
def standardCode (M : Type*) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (φ : Semisentence ℒₒᵣ 1) : M :=
  (Encodable.encode φ : ℕ)

theorem standardCode_injective : Function.Injective (standardCode M) := by
  intro φ ψ eqn
  exact Encodable.encode_injective (Nat.cast_injective eqn)

theorem natCast_dcl (n : ℕ) : DclEmpty (n : M) := by
  refine ⟨“x. x = ↑n”, fun x => ?_⟩
  simp [numeral_eq_natCast]

/-- Keep only the pairs forced by the scheme. This is an external relation. -/
def minimalD (q : Semisentence ℒₒᵣ 1 → M) (u b : M) : Prop :=
  ∃ φ, q φ = u ∧ Defines φ b

omit [M ⊧ₘ* 𝗣𝗔] in
theorem minimalD_def {q : Semisentence ℒₒᵣ 1 → M} (hq : ∀ φ ψ, q φ = q ψ →
    ∀ x : M, Semiformula.Evalbm M ![x] φ ↔ Semiformula.Evalbm M ![x] ψ) :
    IsDEF q (minimalD q) := by
  intro ψ b
  constructor
  · rintro ⟨φ, heq, hb⟩ x
    exact ((hq φ ψ heq x).symm).trans (hb x)
  · exact fun hb => ⟨ψ, rfl, hb⟩

theorem minimalD_pair_bounded {q : Semisentence ℒₒᵣ 1 → M} {c : M}
    (bound : ∀ x : M, DclEmpty x → x ≤ c) (std : ∀ φ, DclEmpty (q φ)) :
    ∀ z : M, minimalD q (π₁ z) (π₂ z) → z < ⟪c,c⟫+1 := by
  rintro z ⟨φ, heq, hφ⟩
  apply lt_succ_iff_le.mpr
  rw [← pair_unpair z]
  exact pair_le_pair (bound _ (heq ▸ std φ)) (bound _ ⟨φ, hφ⟩)

/-- Any model with bounded parameter-free definables has a genuine binary
DEF⁻ expansion in which no formula with finitely many parameters defines USB⁻.
Both schemes use the very same Foundation numbering. -/
theorem existsDEF_noUSB {c : M} (bound : ∀ x : M, DclEmpty x → x ≤ c) :
    ∃ D : M → M → Prop, IsDEF (standardCode M) D ∧
      ∀ (k : ℕ) (θ : Semisentence L2 (k+2)) (params : Fin k → M),
        ¬ UniformSatisfaction (standardCode M) (fun u z =>
          Semiformula.Eval (expanded2 D) (u :> z :> params) Empty.elim θ) := by
  let q := standardCode M
  let A (z : M) := minimalD q (π₁ z) (π₂ z)
  have hab : ∀ z, A z → z < ⟪c,c⟫+1 := minimalD_pair_bounded bound (fun _ => natCast_dcl _)
  have hd : relOf A DofS = minimalD q := by
    funext x y; apply propext
    simp [relOf_DofS, A]
  refine ⟨minimalD q, minimalD_def (fun φ ψ heq x => ?_), ?_⟩
  · rw [standardCode_injective heq]
  · intro k θ params hU
    apply boundedPredicate_noUSB q hab (substD DofS θ) params
    intro φ x
    have hs := eval_substD A DofS θ (q φ :> x :> params)
    rw [hd] at hs
    exact hs.trans (hU φ x)

end PropSnd.Definability
