import TruthLib.PAAxiomPrefixes
import AlphaCentauri.Bootstrapping.Proof.PeanoMinusAxiom

/-! # Standard disquotation for an arbitrary compositional predicate -/
namespace TruthLib.PAStandardDisquotation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PAAxiomPrefixes
open Bootstrapping.Arithmetic (numeral qqEQ qqNEQ qqLT qqNLT)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Only formula-local closed compositional clauses; no standard
disquotation or PA axiom soundness is assumed. -/
structure LocalClauses (T : M → Prop) : Prop where
  top : T (^⊤ : M)
  bot : ¬ T (^⊥ : M)
  eq : ∀ {t u : M}, (ℒₒᵣ).IsClosedSemiterm 0 t → (ℒₒᵣ).IsClosedSemiterm 0 u →
    (T (qqEQ t u) ↔ termVal 0 t = termVal 0 u)
  neq : ∀ {t u : M}, (ℒₒᵣ).IsClosedSemiterm 0 t → (ℒₒᵣ).IsClosedSemiterm 0 u →
    (T (qqNEQ t u) ↔ termVal 0 t ≠ termVal 0 u)
  lt : ∀ {t u : M}, (ℒₒᵣ).IsClosedSemiterm 0 t → (ℒₒᵣ).IsClosedSemiterm 0 u →
    (T (qqLT t u) ↔ termVal 0 t < termVal 0 u)
  nlt : ∀ {t u : M}, (ℒₒᵣ).IsClosedSemiterm 0 t → (ℒₒᵣ).IsClosedSemiterm 0 u →
    (T (qqNLT t u) ↔ ¬ termVal 0 t < termVal 0 u)
  and : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
    (T (p ^⋏ q) ↔ T p ∧ T q)
  or : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
    (T (p ^⋎ q) ↔ T p ∨ T q)
  all : ∀ {p : M}, (ℒₒᵣ).IsSemisentence 1 p →
    (T (qqAll p) ↔ ∀ a : M, T (substs1 ℒₒᵣ (numeral a) p))
  ex : ∀ {p : M}, (ℒₒᵣ).IsSemisentence 1 p →
    (T (qqExs p) ↔ ∃ a : M, T (substs1 ℒₒᵣ (numeral a) p))

private theorem numeralVector_termVal (e : M) :
    termValVec (0 : M) (len e) (numeralVector e) = e := by
  have h := (numeralVector_semiterVec e).isUTerm
  apply nth_ext' (len e) (by simp [h]) rfl
  intro i hi
  rw [nth_termValVec h hi, numeralVector_nth hi, termVal_numeral]

private theorem termValue {n : ℕ} (v : Fin n → M) (t : ClosedSemiterm ℒₒᵣ n) :
    termVal 0 (termSubst ℒₒᵣ (numeralVector (matrixToVec v)) (⌜t⌝ : M)) = t.valb v := by
  have h := numeralVector_semiterVec (matrixToVec v)
  have ht : IsSemiterm ℒₒᵣ (len (matrixToVec v)) (⌜t⌝ : M) := by simp [Semiterm.empty_quote_eq]
  rw [termVal_termSubst h ht, numeralVector_termVal]
  exact termVal_quote t v

private theorem assignedClosedTerm {n : ℕ} (v : Fin n → M) (t : ClosedSemiterm ℒₒᵣ n) :
    (ℒₒᵣ).IsClosedSemiterm 0 (termSubst ℒₒᵣ (numeralVector (matrixToVec v)) (⌜t⌝ : M)) := by
  have h := numeralVector_semiterVec (matrixToVec v)
  have ht : (ℒₒᵣ).IsClosedSemiterm (len (matrixToVec v)) (⌜t⌝ : M) := by
    refine .of_termShift_eq (by simp [Semiterm.empty_quote_eq]) ?_
    have hs : Rew.shift (Rew.emb t : SyntacticSemiterm ℒₒᵣ n) = Rew.emb t := by
      rw [← Rew.comp_app]
      congr 1
      apply Rew.ext
      · intro i; rfl
      · intro i; exact i.elim
    have he := congrArg (fun x : SyntacticSemiterm ℒₒᵣ n =>
      (⌜x⌝ : Bootstrapping.Semiterm M ℒₒᵣ n).val) hs
    simpa [Semiterm.empty_quote_def, Semiterm.quote_def, Bootstrapping.Semiterm.shift] using he
  refine .of_termShift_eq (h.termSubst ht.isSemiterm) ?_
  rw [termShift_termSubsts ht.isSemiterm h, numeralVector_shift, ht.termShift_eq]

/-- External induction on a standard template, with completely arbitrary
values supplied to its variables. This does not replace the separate
internal proof for nonstandard induction matrices. -/
theorem standard_disquotation {T : M → Prop} (cl : LocalClauses T)
    {n : ℕ} (φ : ArithmeticSemisentence n) :
    ∀ v : Fin n → M,
      T (subst ℒₒᵣ (numeralVector (matrixToVec v)) (⌜φ⌝ : M)) ↔ M ⊧/v φ := by
  induction φ using Semiformula.rec' with
  | hverum => intro v; simpa [Sentence.quote_verum] using cl.top
  | hfalsum => intro v; simpa [Sentence.quote_falsum] using cl.bot
  | hrel R v =>
    cases R with
    | eq =>
      intro e
      rw [Matrix.fun_eq_vec_two v]
      have h : (⌜(Semiformula.rel Language.ORing.Rel.eq ![v 0, v 1] : ArithmeticSemisentence _)⌝ : M) =
          qqEQ (⌜v 0⌝ : M) (⌜v 1⌝ : M) := rfl
      rw [h, subst_qqEQ (by simp) (by simp), cl.eq (assignedClosedTerm e (v 0)) (assignedClosedTerm e (v 1)),
        termValue, termValue]
      rfl
    | lt =>
      intro e
      rw [Matrix.fun_eq_vec_two v]
      have h : (⌜(Semiformula.rel Language.ORing.Rel.lt ![v 0, v 1] : ArithmeticSemisentence _)⌝ : M) =
          qqLT (⌜v 0⌝ : M) (⌜v 1⌝ : M) := rfl
      rw [h, subst_qqLT (by simp) (by simp), cl.lt (assignedClosedTerm e (v 0)) (assignedClosedTerm e (v 1)),
        termValue, termValue]
      rfl
  | hnrel R v =>
    cases R with
    | eq =>
      intro e
      rw [Matrix.fun_eq_vec_two v]
      have h : (⌜(Semiformula.nrel Language.ORing.Rel.eq ![v 0, v 1] : ArithmeticSemisentence _)⌝ : M) =
          qqNEQ (⌜v 0⌝ : M) (⌜v 1⌝ : M) := rfl
      rw [h, subst_qqNEQ (by simp) (by simp), cl.neq (assignedClosedTerm e (v 0)) (assignedClosedTerm e (v 1)),
        termValue, termValue]
      rfl
    | lt =>
      intro e
      rw [Matrix.fun_eq_vec_two v]
      have h : (⌜(Semiformula.nrel Language.ORing.Rel.lt ![v 0, v 1] : ArithmeticSemisentence _)⌝ : M) =
          qqNLT (⌜v 0⌝ : M) (⌜v 1⌝ : M) := rfl
      rw [h, subst_qqNLT (by simp) (by simp), cl.nlt (assignedClosedTerm e (v 0)) (assignedClosedTerm e (v 1)),
        termValue, termValue]
      rfl
  | hand p q ihp ihq =>
    intro v
    rw [Sentence.quote_and, substs_and (by simp) (by simp),
      cl.and (subst_numeralVector_closes (.quote p) (by simp)) (subst_numeralVector_closes (.quote q) (by simp)),
      ihp, ihq]
    simp
  | hor p q ihp ihq =>
    intro v
    rw [Sentence.quote_or, substs_or (by simp) (by simp),
      cl.or (subst_numeralVector_closes (.quote p) (by simp)) (subst_numeralVector_closes (.quote q) (by simp)),
      ihp, ihq]
    simp
  | hall p ih =>
    intro v
    rw [Sentence.quote_all, numeralVector_true_all cl.all
      (by simpa using (Language.IsSemisentence.quote (V := M) p)) (by simp)]
    simp [← ih, Semiformula.Evalb]
  | hexs p ih =>
    intro v
    have hp := Language.IsSemisentence.quote (V := M) p
    have hc : (ℒₒᵣ).IsSemisentence 1
        (subst ℒₒᵣ (qVec ℒₒᵣ (numeralVector (matrixToVec v))) (⌜p⌝ : M)) := by
      have h := numeralVector_semiterVec (matrixToVec v)
      apply hp.subst (by simpa using h.qVec)
      rw [Nat.cast_succ, ← matrixToVec_len v, termShift_qVec h, numeralVector_shift]
    rw [Sentence.quote_ex, substs_ex (by simp), cl.ex hc]
    simp only [Semiformula.eval_ex, Semiformula.Evalb]
    apply exists_congr
    intro a
    rw [subst_numeralVector_all_instance (by simpa using hp.isSemiformula)]
    simpa [Semiformula.Evalb] using ih (a :> v)

/-- Compositional truth validates Foundation's actual PA-minus axioms,
not just any externally chosen finite arithmetic theory. -/
theorem paminus_internal_true {T : M → Prop} (cl : LocalClauses T)
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {p : M} (h : p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class) : T p := by
  obtain ⟨φ, hφ, rfl⟩ := (mem_peanoMinus_Δ₁Class_iff p).mp h
  have h0 : subst ℒₒᵣ (0 : M) (⌜φ⌝ : M) = ⌜φ⌝ :=
    subst_eq_self (Language.IsSentence.quote φ).isSemiformula (IsSemitermVec.nil (0 : M)) (by simp)
  have hM : M↓[ℒₒᵣ] ⊧ φ := Theory.models M 𝗣𝗔⁻ hφ
  have ht := (standard_disquotation cl φ ![]).mpr (by simpa [models_iff] using hM)
  simpa [h0] using ht

end TruthLib.PAStandardDisquotation
