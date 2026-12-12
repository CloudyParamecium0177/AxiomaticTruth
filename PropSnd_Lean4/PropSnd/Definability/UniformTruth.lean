import PropSnd.Definability.Obstruction
import PropSnd.Witness.FixedFormula

/-! # From uniform truth to uniform satisfaction in a fixed expansion -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open private eval_lift from PropSnd.Arithmetic.Theory

/-- The internal program substitutes the unary successor numeral of the second
argument for variable 0 in the first. -/
def numeralInstance : Program :=
  .replace .zero (.num (.snd .arg)) (.fst .arg)

/-- In the predicate expansion, retain the original parameters of the
definition of truth and evaluate it on the substituted sentence code. -/
def readGraph (G : Semisentence ℒₒᵣ 3) (θ : Semisentence L (k+1)) : Semisentence L (k+2) :=
  ∃' ((lift G ⇜ ![#0,#1,#2]) ⋏
    (θ ⇜ (#0 :> fun i => #i.succ.succ.succ)))

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

omit [M ⊧ₘ* 𝗣𝗔] in
theorem eval_readGraph {G : Semisentence ℒₒᵣ 3} {inst : M → M → M}
    (hG : ∀ y u z, Semiformula.Evalbm M ![y,u,z] G ↔ y = inst u z) (A : M → Prop) (θ : Semisentence L (k+1))
    (p : Fin k → M) (u z : M) :
    Semiformula.Eval (expanded A) (u :> z :> p) Empty.elim (readGraph G θ) ↔
    Semiformula.Eval (expanded A) (inst u z :> p) Empty.elim θ := by
  have h₃ (g : M) : (fun i => Semiterm.val (expanded A) (g :> u :> z :> p) Empty.elim
      (![(#0 : Semiterm L Empty (k+3)), #1, #2] i)) = ![g,u,z] := by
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
          exact i.elim0
  have hterms (g : M) : (fun i => Semiterm.val (expanded A) (g :> u :> z :> p) Empty.elim
      ((#0 :> fun i : Fin k => (#i.succ.succ.succ : Semiterm L Empty (k+3))) i)) = g :> p := by
    funext i; cases i using Fin.cases <;> rfl
  simp only [readGraph, Semiformula.eval_ex, LogicalConnective.HomClass.map_and,
    Semiformula.eval_substs, h₃, hterms]
  change (∃ g, Semiformula.Eval (expanded A) ![g,u,z] Empty.elim (lift _) ∧ _) ↔ _
  simp [eval_lift, hG]

/-- For actual open formulas of the project's arithmetic syntax, the template
for slot zero is quoted with a fresh binder range. -/
noncomputable def unaryQuote (M : Type*) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]
    (φ : Semisentence ℒₒᵣ 1) : M := PropSnd.Witness.quote 1 ![0] φ

/-- The numeral UTB scheme speaks only about fixed standard templates. -/
def UniformTruth (T : M → Prop) : Prop :=
  ∀ (φ : Semisentence ℒₒᵣ 1) (z : M),
    T (Code.replace 0 (Code.num z) (unaryQuote M φ)) ↔ Semiformula.Evalbm M ![z] φ

theorem boundedPredicate_noUTB {A : M → Prop} {c : M} (bound : ∀ x, A x → x < c)
    (θ : Semisentence L (k+1)) (params : Fin k → M) :
    ¬UniformTruth (fun x => Semiformula.Eval (expanded A) (x :> params) Empty.elim θ) := by
  intro utb
  apply boundedPredicate_noUSB (unaryQuote M) bound (readGraph (binaryApp numeralInstance) θ) params
  intro φ x
  exact (eval_readGraph (G := binaryApp numeralInstance) (inst := fun u z => Code.replace 0 (Code.num z) u)
    (by intro y u z; simp [numeralInstance]) A θ params _ _).trans (utb φ x)

end PropSnd.Definability
