import TruthLib.RigidityReflectionRawGraph

/-! A typed two-input arithmetic syntax compiler for the native
stage-proof macros. Its executable side obtains formulas only as codes;
the typed side is for relating that compiler to pinned proof syntax. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

inductive Macro : ℕ → Type
  | const {k} (f : ArithmeticSemisentence k) : Macro k
  | sigma : Macro 1
  | pi : Macro 1
  | subst {n k} (f : Macro n) (v : Fin n → Semiterm ℒₒᵣ Empty k) : Macro k
  | conj {k} (f g : Macro k) : Macro k
  | disj {k} (f g : Macro k) : Macro k
  | neg {k} (f : Macro k) : Macro k
  | all {k} (f : Macro (k+1)) : Macro k
  | exs {k} (f : Macro (k+1)) : Macro k

namespace Macro
def eval (s p : ArithmeticSemisentence 1) : Macro k → ArithmeticSemisentence k
  | const f => f
  | sigma => s
  | pi => p
  | subst f v => f.eval s p ⇜ v
  | conj f g => f.eval s p ⋏ g.eval s p
  | disj f g => f.eval s p ⋎ g.eval s p
  | neg f => ∼f.eval s p
  | all f => ∀¹ f.eval s p
  | exs f => ∃¹ f.eval s p

noncomputable def raw (s p : ℕ) : Macro k → ℕ
  | const f => ⌜f⌝
  | sigma => s
  | pi => p
  | subst f v => Bootstrapping.subst ℒₒᵣ (matrixToVec (fun i => (⌜v i⌝ : ℕ))) (f.raw s p)
  | conj f g => (f.raw s p) ^⋏ (g.raw s p)
  | disj f g => (f.raw s p) ^⋎ (g.raw s p)
  | neg f => Bootstrapping.neg ℒₒᵣ (f.raw s p)
  | all f => ^∀ (f.raw s p)
  | exs f => ^∃ (f.raw s p)

theorem quote_eq (f : Macro k) (s p : ArithmeticSemisentence 1) :
    f.raw (⌜s⌝ : ℕ) ⌜p⌝ = (⌜f.eval s p⌝ : ℕ) := by
  induction f with
  | subst f v ih => rw [raw, eval, ih, Semisentence.quote_substs]
  | neg f ih =>
    rw [raw, eval, ih]
    simp [Sentence.quote_def, Semiformula.quote_def, LogicalConnective.HomClass.map_neg]
  | const | sigma | pi => rfl
  | conj f g ihf ihg | disj f g ihf ihg => simp [raw, eval, ihf, ihg]
  | all f ih | exs f ih => simp [raw, eval, ih]

private theorem computable_substConst (a : ℕ) :
    Computable (fun b : ℕ => Bootstrapping.subst ℒₒᵣ a b) :=
  computable_iff_sigma1.mpr (by definability)

private theorem computable_rawAnd : Computable (fun z : ℕ × ℕ => z.1 ^⋏ z.2) := by
  have h : Computable (fun b : ℕ => (π₁ b) ^⋏ (π₂ b)) := computable_iff_sigma1.mpr (by definability)
  have p : Computable (fun z : ℕ × ℕ => Nat.pair z.1 z.2) :=
    (show Primrec (fun z : ℕ × ℕ => Nat.pair z.1 z.2) from by primrec).to_comp
  exact (h.comp p).of_eq (by intro z; simp [← nat_pair_eq])

private theorem computable_rawOr : Computable (fun z : ℕ × ℕ => z.1 ^⋎ z.2) := by
  have h : Computable (fun b : ℕ => (π₁ b) ^⋎ (π₂ b)) := computable_iff_sigma1.mpr (by definability)
  have p : Computable (fun z : ℕ × ℕ => Nat.pair z.1 z.2) :=
    (show Primrec (fun z : ℕ × ℕ => Nat.pair z.1 z.2) from by primrec).to_comp
  exact (h.comp p).of_eq (by intro z; simp [← nat_pair_eq])

private theorem computable_neg : Computable (Bootstrapping.neg ℒₒᵣ : ℕ → ℕ) :=
  computable_iff_sigma1.mpr (by definability)
private theorem computable_all : Computable (fun x : ℕ => ^∀ x) :=
  computable_iff_sigma1.mpr (by definability)
private theorem computable_exs : Computable (fun x : ℕ => ^∃ x) :=
  computable_iff_sigma1.mpr (by definability)

set_option maxHeartbeats 1200000 in
theorem computable_raw (f : Macro k) : Computable (fun z : ℕ × ℕ => f.raw z.1 z.2) := by
  induction f with
  | const f => exact Computable.const (⌜f⌝ : ℕ)
  | sigma => exact Computable.fst
  | pi => exact Computable.snd
  | subst f v ih =>
    unfold raw
    exact (computable_substConst _).comp ih
  | conj f g ihf ihg =>
    unfold raw
    exact computable_rawAnd.comp (ihf.pair ihg)
  | disj f g ihf ihg =>
    unfold raw
    exact computable_rawOr.comp (ihf.pair ihg)
  | neg f ih =>
    unfold raw
    exact computable_neg.comp ih
  | all f ih =>
    unfold raw
    exact computable_all.comp ih
  | exs f ih =>
    unfold raw
    exact computable_exs.comp ih

end Macro
end TruthLib.RigidityFullReflection
