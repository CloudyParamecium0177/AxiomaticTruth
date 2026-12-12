import TruthLib.ModernDerivationRules
import TruthLib.PAAssignmentClosure
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth

namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bootstrapping.Arithmetic (numeral numeral_semiterm)
open PAAssignmentClosure (termFvAssign_shift_fixed)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {A : Theory ℒₒᵣ} [A.Δ₁]

/-- The local sentence clauses used below. REG is explicitly included, and
only its single-place, closed-term specialization is needed for the
existential proof rule. Nothing here is global proof soundness. -/
structure LocalSentenceReadout (T : M → Prop) : Prop where
  top : T (^⊤ : M)
  bot : ¬T (^⊥ : M)
  neg : ∀ {p}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬T p)
  conj : ∀ {p q}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q → (T (p ^⋏ q) ↔ T p ∧ T q)
  disj : ∀ {p q}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q → (T (p ^⋎ q) ↔ T p ∨ T q)
  all : ∀ {p}, (ℒₒᵣ).IsSemisentence 1 p →
    (T (qqAll p) ↔ ∀ a, T (substs1 ℒₒᵣ (numeral a) p))
  exs : ∀ {p}, (ℒₒᵣ).IsSemisentence 1 p →
    (T (qqExs p) ↔ ∃ a, T (substs1 ℒₒᵣ (numeral a) p))
  reg : ∀ {p t u}, (ℒₒᵣ).IsSemisentence 1 p →
    (ℒₒᵣ).IsClosedSemiterm 0 t → (ℒₒᵣ).IsClosedSemiterm 0 u →
    termVal 0 t = termVal 0 u →
    (T (substs1 ℒₒᵣ t p) ↔ T (substs1 ℒₒᵣ u p))

private theorem fvAssign_shift_tail {p : M} (hp : IsUFormula ℒₒᵣ p) (e : M) :
    fvAssign e (Bootstrapping.shift ℒₒᵣ p) = fvAssign (sndIdx e) p := by
  rcases nil_or_adjoin e with rfl | ⟨a,e,rfl⟩
  · have h : ∀ i : M, (0 : M).[i] = ((0 : M) ∷ 0).[i] := by
      intro i
      rcases zero_or_succ i with rfl | ⟨i,rfl⟩ <;> simp
    rw [fvAssign_congr h (Bootstrapping.shift ℒₒᵣ p), fvAssign_shift hp]
    simp [sndIdx,pi₂_zero]
  · simpa using (fvAssign_shift (b := a) (f := e) hp)

/-- Open-formula soundness laws from the sentence clauses by actual
arithmetic closing substitutions. Axiom truth remains a separate input. -/
theorem LocalSentenceReadout.ruleReadout {T : M → Prop} (cl : LocalSentenceReadout T)
    (ax : ∀ p ∈ A.Δ₁Class, ∀ e, T (fvAssign e p)) :
    RuleReadout (fun p e => T (fvAssign e p)) A where
  verum e := by simpa only [fvAssign_verum] using cl.top
  neg p hp e := by
    rw [fvAssign_neg hp.isUFormula]
    exact cl.neg (PAAssignmentClosure.fvAssign_closes e hp)
  and p q hp hq e := by
    rw [fvAssign_and hp.isUFormula hq.isUFormula]
    exact cl.conj (PAAssignmentClosure.fvAssign_closes e hp) (PAAssignmentClosure.fvAssign_closes e hq)
  or p q hp hq e := by
    rw [fvAssign_or hp.isUFormula hq.isUFormula]
    exact cl.disj (PAAssignmentClosure.fvAssign_closes e hp) (PAAssignmentClosure.fvAssign_closes e hq)
  all p hp e := by
    rw [fvAssign_all hp.isUFormula, cl.all (PAAssignmentClosure.fvAssign_closes e hp)]
    simp only [fvAssign_free hp]
  exs p t hp ht e := by
    intro h
    rw [fvAssign_exs hp.isUFormula, cl.exs (PAAssignmentClosure.fvAssign_closes e hp)]
    rw [fvAssign_substs1 ht hp] at h
    let u := termFvAssign e t
    have hu : (ℒₒᵣ).IsClosedSemiterm 0 u :=
      .of_termShift_eq ht.termFvAssign (termFvAssign_shift_fixed e ht.isUTerm)
    refine ⟨termVal 0 u, ?_⟩
    apply (cl.reg (PAAssignmentClosure.fvAssign_closes e hp) hu (.numeral 0 (termVal 0 u)) ?_).mp h
    simp
  shift p hp a e := by rw [fvAssign_shift hp.isUFormula]
  shiftTail p hp e := by rw [fvAssign_shift_tail hp.isUFormula]
  axiomTrue := ax

end TruthLib.FirstOrderReflection
