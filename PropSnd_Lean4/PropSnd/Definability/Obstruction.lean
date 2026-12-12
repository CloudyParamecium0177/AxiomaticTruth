import PropSnd.Definability.BoundedPredicate
import PropSnd.Definability.Parameters
import PropSnd.Hilbert.Object

namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert.Object

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

/-- Unary uniform satisfaction for standard arithmetic formulas and arbitrary
arguments of the model. No condition on the value at other codes. -/
def UniformSatisfaction (q : Semisentence ℒₒᵣ 1 → M) (S : M → M → Prop) : Prop :=
  ∀ (φ : Semisentence ℒₒᵣ 1) (x : M), S (q φ) x ↔ Semiformula.Evalbm M ![x] φ

/-- Paper I, bounded-predicate lemma. Even with any finite tuple of parameters,
a formula in the expansion by a bounded external predicate cannot define
uniform satisfaction. The proof works for every assignment of codes to standard
formulas, and so in particular for every Gödel numbering. -/
theorem boundedPredicate_noUSB (q : Semisentence ℒₒᵣ 1 → M)
    {A : M → Prop} {c : M} (bound : ∀ x, A x → x < c)
    (θ : Semisentence L (k+2)) (params : Fin k → M) :
    ¬ UniformSatisfaction q (fun u z =>
      Semiformula.Eval (expanded A) (u :> z :> params) Empty.elim θ) := by
  intro usb
  obtain ⟨B, h, dh, bh, U, read⟩ := boundedFactor bound θ
  let t (u z : M) := h (adjoin u (adjoin z (packV params)))
  have dt : Language.DefinableFunction₂ ℒₒᵣ t := by unfold t; definability
  let R (v : Fin 3 → M) := t (v 0) (v 1) ∉ v 2
  have dR : Language.Definable ℒₒᵣ R := by unfold R; definability
  obtain ⟨p, ψ, hψ⟩ := packParameters dR
  let δ : Semisentence ℒₒᵣ 1 :=
    “z. ∃ a w u x, !pairDef z a w ∧ !pairDef w u x ∧ !ψ a u z x”
  have hδ (u x : M) :
      Semiformula.Evalbm M ![⟪p,⟪u,x⟫⟫] δ ↔ t u ⟪p,⟪u,x⟫⟫ ∉ x := by
    simp [δ, pair_ext_iff]
    have vEq : (fun i => Semiterm.val (standardModel M) ![x,u,⟪u,x⟫,p,⟪p,⟪u,x⟫⟫] Empty.elim
        (![(#3 : Semiterm ℒₒᵣ Empty 5),#1,#4,#0] i)) = ![p,u,⟪p,⟪u,x⟫⟫,x] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              exact i.elim0
    rw [vEq]
    exact hψ ![u,⟪p,⟪u,x⟫⟫,x]
  let u := q δ
  let z (x : M) := ⟪p,⟪u,x⟫⟫
  let f (x : M) := t u (z x)
  have df : Language.DefinableFunction₁ ℒₒᵣ f := by unfold f z; definability
  have sel (x : M) : U (f x) ↔ f x ∉ x := by
    have hr := read (packV (u :> z x :> params))
    simp only [packV_get] at hr
    exact hr.symm.trans ((usb δ (z x)).trans (hδ u x))
  obtain ⟨x, _, y, _, eqn, yes, no⟩ := oppositeBits (f := f) B (fun x _ => bh _)
  have uy : U (f y) := (sel y).mpr (eqn ▸ no)
  exact (sel x).mp (eqn ▸ uy) yes

end PropSnd.Definability
