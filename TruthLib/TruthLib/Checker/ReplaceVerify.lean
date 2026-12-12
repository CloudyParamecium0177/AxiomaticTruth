module

public import TruthLib.Checker.ReplaceProof
public import TruthLib.Checker.ReplacePR

/-!
# Object-theoretic verification

The sentence verified below asserts totality and uniqueness on every input,
and checks the *same* output against the given finite-extension checker and
the same terminal sequent whenever the input was accepted.  The typed
source and target theories are parameters of a metatheorem. The extra
axiom table and the proof number are quantified *inside* the sentence.
-/

@[expose] public section
namespace TruthLib.Checker.Replace
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T U : ArithmeticTheory} [T.Δ₁] [U.Δ₁]

/-- Full functionality of the three-input program; no well-formedness
condition on the input, on the label, or on the replacement code. -/
theorem total :
    𝗜𝚺₁ ⊢ (“∀ g q d, ∃ y, !graph y g q d ∧ ∀ z, !graph z g q d → z = y” : ArithmeticSentence) := by
  apply Arithmetic.complete.{0}
  intro W _ _
  simp [models_iff]

/-- The same concrete arithmetic graph checked in models, on a standard
input, gives exactly the executable primitive recursive output. -/
theorem graph_translate (g q d : ℕ) (z : V) :
    (V ⊧/![z,(g : V),(q : V),(d : V)] graph.val) ↔ z = (translate g q d : V) := by
  rw [cast_translate]
  exact (run_defined (V := V)).df ![z,(g : V),(q : V),(d : V)]

noncomputable def verified (T U : ArithmeticTheory) [T.Δ₁] [U.Δ₁] (g q : ℕ) :
    ArithmeticSentence :=
  “∀ k d, ∃ y, !graph y !!(↑g) !!(↑q) d ∧
      (∀ z, !graph z !!(↑g) !!(↑q) d → z = y) ∧
      (!(Finite.blueprint T).fixpointDef d k →
       (!(Finite.blueprint U).fixpointDef y k ∧ ∀ s, !fstIdxDef s d → !fstIdxDef s y))”

theorem verified_iff (g q : ℕ) :
    V↓[ℒₒᵣ] ⊧ verified T U g q ↔
      ∀ k d : V, Finite.Derivation T k d →
        Finite.Derivation U k (run (g : V) (q : V) d) ∧
        fstIdx (run (g : V) (q : V) d) = fstIdx d := by
  simp [models_iff,verified,Finite.Derivation,(Finite.construction T).eval_fixpointDef,
    (Finite.construction U).eval_fixpointDef, Matrix.constant_eq_singleton, numeral_eq_natCast, eq_comm]

/-- A single standard input certificate can be used unchanged in every
model by absoluteness of the checker; no model-dependent selection. -/
theorem seed {g q : ℕ} (hq : Bootstrapping.Proof U q g) (k : V) :
    Finite.Proof U k (q : V) (g : V) := by
  have h : Bootstrapping.Proof U (q : V) (g : V) :=
    (Defined.shigmaOne_absolute V (φ := Bootstrapping.proof U)
      (R := fun v ↦ Bootstrapping.Proof U (v 0) (v 1))
      (R' := fun v ↦ Bootstrapping.Proof U (v 0) (v 1))
      Bootstrapping.Proof.defined Bootstrapping.Proof.defined ![q,g]).mp hq
  exact ⟨h.1,Finite.derivation_of_base h.2⟩

theorem verify {g q : ℕ} (hq : Bootstrapping.Proof U q g)
    (h : ∀ (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
      ∀ p : W, p ≠ (g : W) → p ∈ T.Δ₁Class → p ∈ U.Δ₁Class) :
    𝗜𝚺₁ ⊢ verified T U g q := by
  apply Arithmetic.complete.{0}
  intro W _ _
  apply (verified_iff g q).mpr
  intro k d hd
  exact (derivation (seed hq k) (fun p hp ↦ Or.imp_left (h W p hp)) hd).symm

end TruthLib.Checker.Replace
