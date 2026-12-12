import TruthLib.BoundedRelations
import TruthLib.PaperIConversionTyping
import TruthLib.PaperINonprime

/-!
# Definable Elements and Uniform Truth: classification over PA

The positive and negative proofs use exactly the same Foundation arithmetic
syntax, quotation, successor numerals and substitution. In particular, no
translation of nonstandard Gödel codes from a different checker is assumed.
-/

namespace TruthLib.DefinableElements

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {ξ : Type} {k : ℕ}

/-- §3, with the paper's binary expansion left intact. There is no coding
hypothesis on the relation and no induction in the expanded language. -/
theorem boundedDEF_noUSB (D : M → M → Prop) {c : M}
    (bound : ∀ u v, D u v → u < c ∧ v < c)
    (θ : Semiformula DefLanguage ξ 2) (p : ξ → M) :
    ¬ USBScheme (fun u a => θ.Eval (s := expanded D) ![u,a] p) := by
  let A : Tarski.Structure (BoundedRelations.relational BinaryRel) M :=
    { func := fun _ f _ => nomatch f
      rel := fun | _, .d, v => D (v 0) (v 1) }
  have hb : BoundedRelations.Bounded A := by
    intro n r
    cases r with
    | d =>
      refine ⟨c, ?_⟩
      intro v hv i
      match i with
      | ⟨0, _⟩ => exact (bound (v 0) (v 1) hv).1
      | ⟨1, _⟩ => exact (bound (v 0) (v 1) hv).2
  exact BoundedRelations.noUSB A hb p θ (fun φ => ⌜φ⌝)

/-- The reverse conversion of §5 preserves the entire assignment of parameters. -/
theorem boundedDEF_noUTB (D : M → M → Prop) {c : M}
    (bound : ∀ u v, D u v → u < c ∧ v < c)
    (θ : Semiformula DefLanguage ξ 1) (p : ξ → M) :
    ¬ UTBScheme (fun s => θ.Eval (s := expanded D) ![s] p) :=
  fun h => boundedDEF_noUSB D bound (fromUnary θ) p (fromUnary_USB D θ p h)

/-- In the noncofinal case the *specific* relation consisting of the pairs
forced by the standard DEF axioms is a counterexample, even with parameters. -/
theorem minimalD_noUTB (h : ¬ CofinalDefinitions M)
    (θ : Semiformula DefLanguage ξ 1) (p : ξ → M) :
    ¬ UTBScheme (fun s => θ.Eval (s := expanded minimalD) ![s] p) := by
  obtain ⟨_, hb⟩ := minimalD_bounded h
  exact boundedDEF_noUTB _ hb θ p

/-- Forget no parameters when one moves the last slots of a semisentence to
Foundation's free-variable alphabet. Only the argument of truth stays bound. -/
def truthWithParams (θ : Semisentence DefLanguage (k+1)) :
    Semiformula DefLanguage (Fin k) 1 :=
  Rew.bind (L := DefLanguage) (Fin.cases (#0 : Semiterm DefLanguage (Fin k) 1) (fun i => &i))
    Empty.elim ▹ θ

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem eval_truthWithParams (D : M → M → Prop)
    (θ : Semisentence DefLanguage (k+1)) (p : Fin k → M) (s : M) :
    (truthWithParams θ).Eval (s := expanded D) ![s] p ↔
      θ.Eval (s := expanded D) (s :> p) Empty.elim := by
  have hv : (fun i => Semiterm.val (s := expanded D) ![s] p
      (Fin.cases (#0 : Semiterm DefLanguage (Fin k) 1) (fun j => &j) i)) = s :> p := by
    funext i; cases i using Fin.cases <;> rfl
  simp [truthWithParams, Semiformula.eval_rew, Function.comp_def, hv]
  exact Iff.of_eq (congrArg (fun f => θ.Eval (s := expanded D) (s :> p) f) (Subsingleton.elim ..))

/-- The explicit negative half, with the tuple convention of the original
formalization. The bound, parameters and truth arguments need not be standard. -/
theorem existsDEF_noUTB (h : ¬ CofinalDefinitions M) :
    ∃ (D : M → M → Prop) (c : M), DefScheme D ∧
      (∀ u v, D u v → u < c ∧ v < c) ∧
      ∀ (k : ℕ) (θ : Semisentence DefLanguage (k+1)) (p : Fin k → M),
        ¬ UTBScheme (fun s => θ.Eval (s := expanded D) (s :> p) Empty.elim) := by
  obtain ⟨c, hb⟩ := minimalD_bounded h
  refine ⟨minimalD,c,minimalD_scheme,hb,?_⟩
  intro k θ p hθ
  apply minimalD_noUTB h (truthWithParams θ) p
  intro φ x
  exact (eval_truthWithParams minimalD θ p _).trans (hθ φ x)

/-- Paper I, Theorem 1. No restriction beyond DEF is imposed on nonstandard
codes. The same parameter-free formula works for *all* cofinal expansions. -/
theorem allDEF_defineUTB_iff_cofinal :
    (∀ D : M → M → Prop, DefScheme D →
      ∃ (k : ℕ) (θ : Semisentence DefLanguage (k+1)) (p : Fin k → M),
        UTBScheme (fun s => θ.Eval (s := expanded D) (s :> p) Empty.elim)) ↔
    CofinalDefinitions M := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨D,_,hd,_,bad⟩ := existsDEF_noUTB hn
    obtain ⟨k,θ,p,hθ⟩ := h D hd
    exact bad k θ p hθ
  · intro cof D hd
    exact ⟨0, toUnary usbFormula, ![], cofinal_defines_UTB D hd cof⟩

end TruthLib.DefinableElements
