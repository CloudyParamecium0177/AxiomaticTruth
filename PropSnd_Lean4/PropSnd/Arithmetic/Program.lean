import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-! Arithmetic programs on one packed argument. Each program has a fixed
parameter-free first-order graph. Iteration uses the sequence construction
in IΣ₁; its counter ranges over the model. -/
namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open scoped LO.FirstOrder

inductive Program
  | arg | zero | one
  | plus (p q : Program) | times (p q : Program)
  | minus (p q : Program)
  | quot (p q : Program)
  | modulo (p q : Program)
  | ins (p q : Program)
  | pair (p q : Program) | fst (p : Program) | snd (p : Program)
  | length (p : Program) | entry (s i : Program) | snoc (s x : Program)
  | condEq (p q yes no : Program)
  | call (f x : Program)
  /-- Input ⟪n,t⟫. Base gets t; step gets ⟪k,⟪previous,t⟫⟫. -/
  | recN (base step : Program)

namespace Program
private def binaryGraph (f : 𝚺₁.Semisentence 3) (p q : 𝚺₁.Semisentence 2) :
    𝚺₁.Semisentence 2 := .mkSigma “y x. ∃ a b, !p a x ∧ !q b x ∧ !f y a b”

private def composeGraph (f p : 𝚺₁.Semisentence 2) : 𝚺₁.Semisentence 2 :=
  .mkSigma “y x. ∃ a, !p a x ∧ !f y a”

private def blueprint (base step : 𝚺₁.Semisentence 2) : PR.Blueprint 1 where
  zero := base
  succ := .mkSigma “y z k t. ∃ u v, !pairDef u z t ∧ !pairDef v k u ∧ !step y v”

def graph : Program → 𝚺₁.Semisentence 2
  | .arg => .mkSigma “y x. y = x”
  | .zero => .mkSigma “y x. y = 0”
  | .one => .mkSigma “y x. y = 1”
  | .plus p q => binaryGraph (.mkSigma “y a b. y = a + b”) p.graph q.graph
  | .times p q => binaryGraph (.mkSigma “y a b. y = a * b”) p.graph q.graph
  | .minus p q => binaryGraph (subDef.ofZero _) p.graph q.graph
  | .quot p q => binaryGraph (divDef.ofZero _) p.graph q.graph
  | .modulo p q => binaryGraph (remDef.ofZero _) p.graph q.graph
  | .ins p q => binaryGraph (insertDef.ofZero _) p.graph q.graph
  | .pair p q => binaryGraph (pairDef.ofZero _) p.graph q.graph
  | .fst p => composeGraph (pi₁Def.ofZero _) p.graph
  | .snd p => composeGraph (pi₂Def.ofZero _) p.graph
  | .length p => composeGraph lenDef p.graph
  | .entry s i => binaryGraph nthDef s.graph i.graph
  | .snoc s x => binaryGraph concatDef s.graph x.graph
  | .condEq p q a b =>
    .mkSigma “y x. ∃ u v, !p.graph u x ∧ !q.graph v x ∧
      ((u = v ∧ !a.graph y x) ∨ (u ≠ v ∧ !b.graph y x))”
  | .call f x => composeGraph f.graph x.graph
  | .recN b s =>
    .mkSigma “y x. ∃ n t, !pairDef x n t ∧ !(blueprint b.graph s.graph).resultDef y n t”

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗜𝚺₁]

structure Implementation (g : 𝚺₁.Semisentence 2) (V : Type*) [ORingStructure V] where
  run : V → V
  spec : 𝚺₁-Function₁ run via g

private noncomputable def recursion {b s} (B : Implementation b V) (S : Implementation s V) :
    PR.Construction V (blueprint b s) where
  zero v := B.run (v 0)
  succ v k z := S.run ⟪k, ⟪z, v 0⟫⟫
  zero_defined := B.spec
  succ_defined := .mk fun v => by simp [blueprint, S.spec.iff]

noncomputable def impl : (p : Program) → Implementation p.graph V
  | .arg => ⟨id, .mk fun _ => by simp [graph]⟩
  | .zero => ⟨fun _ => 0, .mk fun _ => by simp [graph]⟩
  | .one => ⟨fun _ => 1, .mk fun _ => by simp [graph]⟩
  | .plus p q => ⟨fun x => (impl p).run x + (impl q).run x,
      .mk fun _ => by simp [graph, binaryGraph, (impl p).spec.iff, (impl q).spec.iff]⟩
  | .times p q => ⟨fun x => (impl p).run x * (impl q).run x,
      .mk fun _ => by simp [graph, binaryGraph, (impl p).spec.iff, (impl q).spec.iff]⟩
  | .minus p q => ⟨fun x => (impl p).run x - (impl q).run x,
      .mk fun _ => by simp [graph, binaryGraph, (impl p).spec.iff, (impl q).spec.iff]⟩
  | .quot p q => ⟨fun x => (impl p).run x / (impl q).run x,
      .mk fun _ => by simp [graph, binaryGraph, (impl p).spec.iff, (impl q).spec.iff]⟩
  | .modulo p q => ⟨fun x => (impl p).run x % (impl q).run x,
      .mk fun _ => by simp [graph, binaryGraph, (impl p).spec.iff, (impl q).spec.iff]⟩
  | .ins p q => ⟨fun x => insert ((impl p).run x) ((impl q).run x),
      .mk fun _ => by simp [graph, binaryGraph, (impl p).spec.iff, (impl q).spec.iff]⟩
  | .pair p q => ⟨fun x => ⟪(impl p).run x, (impl q).run x⟫,
      .mk fun _ => by simp [graph, binaryGraph, (impl p).spec.iff, (impl q).spec.iff]⟩
  | .fst p => ⟨fun x => π₁ ((impl p).run x),
      .mk fun _ => by simp [graph, composeGraph, (impl p).spec.iff]⟩
  | .snd p => ⟨fun x => π₂ ((impl p).run x),
      .mk fun _ => by simp [graph, composeGraph, (impl p).spec.iff]⟩
  | .length p => ⟨fun x => len ((impl p).run x),
      .mk fun _ => by simp [graph, composeGraph, (impl p).spec.iff]⟩
  | .entry p q => ⟨fun x => nth ((impl p).run x) ((impl q).run x),
      .mk fun _ => by simp [graph, binaryGraph, (impl p).spec.iff, (impl q).spec.iff]⟩
  | .snoc p q => ⟨fun x => concat ((impl p).run x) ((impl q).run x),
      .mk fun _ => by simp [graph, binaryGraph, (impl p).spec.iff, (impl q).spec.iff]⟩
  | .condEq p q a b => ⟨fun x => if (impl p).run x = (impl q).run x then (impl a).run x else (impl b).run x,
      .mk fun v => by
        classical
        simp [graph, (impl p).spec.iff, (impl q).spec.iff,
          (impl a).spec.iff, (impl b).spec.iff]
        split_ifs <;> simp_all⟩
  | .call f p => ⟨fun x => (impl f).run ((impl p).run x),
      .mk fun _ => by simp [graph, composeGraph, (impl p).spec.iff, (impl f).spec.iff]⟩
  | .recN b s => ⟨fun x => (recursion (impl b) (impl s)).result ![π₂ x] (π₁ x),
      .mk fun v => by
        simp [graph, (recursion (impl b) (impl s)).result_defined_iff]
        constructor
        · rintro ⟨n, t, eq, h⟩; simp [eq, h, Matrix.constant_eq_singleton]
        · intro h; exact ⟨π₁ (v 1), π₂ (v 1), by simp, h⟩⟩

noncomputable abbrev eval (p : Program) : V → V := (impl p).run

@[simp] theorem eval_arg (x : V) : (arg ).eval x = (x) := rfl
@[simp] theorem eval_zero (x : V) : (zero ).eval x = (0) := rfl
@[simp] theorem eval_one (x : V) : (one ).eval x = (1) := rfl
@[simp] theorem eval_plus (p q : Program) (x : V) : (plus p q).eval x = (p.eval x + q.eval x) := rfl
@[simp] theorem eval_times (p q : Program) (x : V) : (times p q).eval x = (p.eval x * q.eval x) := rfl
@[simp] theorem eval_minus (p q : Program) (x : V) : (minus p q).eval x = (p.eval x - q.eval x) := rfl
@[simp] theorem eval_quot (p q : Program) (x : V) : (quot p q).eval x = (p.eval x / q.eval x) := rfl
@[simp] theorem eval_modulo (p q : Program) (x : V) : (modulo p q).eval x = (p.eval x % q.eval x) := rfl
@[simp] theorem eval_ins (p q : Program) (x : V) : (ins p q).eval x = (insert (p.eval x) (q.eval x)) := rfl
@[simp] theorem eval_pair (p q : Program) (x : V) : (pair p q).eval x = (⟪p.eval x, q.eval x⟫) := rfl
@[simp] theorem eval_fst (p : Program) (x : V) : (fst p).eval x = (π₁ (p.eval x)) := rfl
@[simp] theorem eval_snd (p : Program) (x : V) : (snd p).eval x = (π₂ (p.eval x)) := rfl
@[simp] theorem eval_length (p : Program) (x : V) : (length p).eval x = (len (p.eval x)) := rfl
@[simp] theorem eval_entry (p q : Program) (x : V) : (entry p q).eval x = (nth (p.eval x) (q.eval x)) := rfl
@[simp] theorem eval_snoc (p q : Program) (x : V) : (snoc p q).eval x = (concat (p.eval x) (q.eval x)) := rfl
@[simp] theorem eval_call (p q : Program) (x : V) : (call p q).eval x = (p.eval (q.eval x)) := rfl
@[simp] theorem eval_condEq (p q a b : Program) (x : V) : (condEq p q a b).eval x = (if p.eval x = q.eval x then a.eval x else b.eval x) := rfl

@[simp] theorem eval_rec_zero (b s : Program) (t : V) :
    (recN b s).eval ⟪0, t⟫ = b.eval t := by simp [eval, impl, recursion]
@[simp] theorem eval_rec_succ (b s : Program) (n t : V) :
    (recN b s).eval ⟪n+1, t⟫ = s.eval ⟪n, ⟪(recN b s).eval ⟪n,t⟫, t⟫⟫ := by
  simp [eval, impl, recursion]

end Program
end PropSnd.Arithmetic
