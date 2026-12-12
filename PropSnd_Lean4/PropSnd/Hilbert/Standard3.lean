import PropSnd.Round3
import PropSnd.Hilbert.ClosedSubst

/-!
# Round 4: the expanded standard model satisfies the round-3 theories

This file is new in round 4. It extends the round-2 check of `Hilbert/Standard.lean`
to every object theory introduced in round 3: the nonvacuous theories of G9
(`CbaseNV`, `CTminusNV`, `CSndNV`, `CIndNV`, `CTSndNV`, `CT0NV`), the theories of
Proposition 3.3 (`BoolBase`, `BPRef`, `BInd`) and the six theories of Theorem 4.1
(`CTtermMinus`, `CTtermA`, `CTtermR`, `CT0term` and their nonvacuous versions).

The model is the round-2 expansion `(ℕ, StdT)`: `StdT` is defined by recursion on a
depth bound (`Hilbert/Standard.lean`). This is a concrete check in the standard model;
it is not used in any proof of an object-level derivability result.

The only new ingredient is the clause over all closed terms for `StdT`
(`stdT_termClauses`): for a closed term `t`, `θ[t/v]` and `θ[val(t)‾/v]` have the
same standard truth value (`holds_replace_congr`), by recursion on the depth and the
commutation of closed substitutions from `Hilbert/ClosedSubst.lean`.
-/

namespace PropSnd.Hilbert.Standard3
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open PropSnd.Hilbert.Standard PropSnd.Hilbert.Object PropSnd.Hilbert.Poly
open Code

/-! ### The clause over all closed terms for `StdT` -/

/-- For closed terms with equal values, substituting either gives the same truth
value at every fuel. -/
theorem holds_replace_congr {t t' : ℕ} (ht : ClosedTerm t) (ht' : ClosedTerm t')
    (h : value t = value t') : ∀ k f v : ℕ, Holds k (replace v t f) ↔ Holds k (replace v t' f) := by
  intro k
  induction k with
  | zero => intro f v; simp [Holds]
  | succ k ih =>
    intro f v
    rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
    · rw [sub_eqn, sub_eqn, holds_eqn, holds_eqn, Subst.value_replaceTerm_congr h a,
        Subst.value_replaceTerm_congr h b]
    · rw [Code.sub_neg, Code.sub_neg, holds_neg, holds_neg, ih p v]
    · rw [sub_and, sub_and, holds_and, holds_and, ih p v, ih q v]
    · rw [sub_allQ, sub_allQ]
      by_cases e : y = v
      · simp only [e, if_true]
      · simp only [e, if_false, holds_allQ]
        refine forall_congr' fun a => ?_
        rw [Subst.replace_comm e (num_closed a) ht, Subst.replace_comm e (num_closed a) ht']
        exact ih _ v

/-- For a closed term `t`, `StdT(θ[t/v]) ↔ StdT(θ[val(t)‾/v])` when `∀v θ` is a sentence. -/
theorem stdT_replace_closed {v f t : ℕ} (hs : Sent (allQ v f)) (ht : ClosedTerm t) :
    StdT (replace v t f) ↔ StdT (replace v (num (value t)) f) := by
  obtain ⟨k, hk⟩ := depth_exists f
  rw [stdT_iff (depth_replace v t hk), stdT_iff (depth_replace v _ hk),
    holds_replace_congr ht (num_closed (value t)) (val_num _).symm (k+1) f v]
  simp [Subst.sentInstanceTerm hs ht, sentInstance hs]

/-- `StdT` satisfies the clauses of `CT⁻_term` (quantifier clause over all closed
terms, vacuous quantification included). -/
theorem stdT_termClauses : TermClauses StdT where
  toAtomBool := stdT_clauses.toAtomBool
  allQ v f hs := by
    rw [stdT_clauses.allQ v f hs]
    constructor
    · intro h t ht; exact (stdT_replace_closed hs ht).mpr (h _)
    · intro h a; exact h _ (num_closed a)

/-! ### Satisfaction of the single axioms -/

open private allGraph instGraph from PropSnd.Arithmetic.Theory

private theorem models_singleton {σ : Sentence L} (h : (expanded StdT).toStruc ⊧ σ) :
    (expanded StdT).toStruc ⊧* ({σ} : Theory L) := by
  letI := expanded StdT
  change ℕ ⊧ₘ* ({σ} : Theory L)
  exact modelsTheory_iff.mpr fun hτ => by rw [Set.mem_singleton_iff.mp hτ]; exact h

private theorem clause_parts :
    ((expanded StdT).toStruc ⊧ atomClause) ∧ ((expanded StdT).toStruc ⊧ negClause) ∧
      ((expanded StdT).toStruc ⊧ conjClause) := by
  have h := satisfies_clauseSentence stdT_clauses
  letI := expanded StdT
  change (ℕ ⊧ₘ atomClause) ∧ (ℕ ⊧ₘ negClause) ∧ (ℕ ⊧ₘ conjClause) ∧ (ℕ ⊧ₘ quantClause) at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem models_PAL : (expanded StdT).toStruc ⊧* PAL := by
  letI := expanded StdT
  have h : ℕ ⊧ₘ* Object.Cbase := models_Cbase
  change ℕ ⊧ₘ* PAL
  exact (ModelsTheory.add_iff.mp h).1

theorem models_typingAx : (expanded StdT).toStruc ⊧ typing := (models_typing StdT).mpr stdT_typing
theorem models_sndHAx : (expanded StdT).toStruc ⊧ sndH := (models_sndH StdT).mpr stdT_sndH
theorem models_propRefHAx : (expanded StdT).toStruc ⊧ propRefH :=
  (models_propRefH StdT).mpr (propRefH_of_induction stdT_clauses stdT_thetaInduction)

theorem models_inductionRaw : (expanded StdT).toStruc ⊧* inductionRaw := by
  letI := expanded StdT
  change ℕ ⊧ₘ* inductionRaw
  refine modelsTheory_iff.mpr fun hσ => ?_
  obtain ⟨⟨k, p⟩, rfl⟩ := hσ
  exact satisfies_inductionSentenceRaw stdT_clauses stdT_typing stdT_sndH p

theorem models_inductionTs : (expanded StdT).toStruc ⊧* inductionTs := by
  letI := expanded StdT
  change ℕ ⊧ₘ* inductionTs
  refine modelsTheory_iff.mpr fun hσ => ?_
  obtain ⟨⟨k, p⟩, rfl⟩ := hσ
  exact satisfies_inductionSentence stdT_clauses stdT_sndH p

theorem models_quantClauseNV : (expanded StdT).toStruc ⊧ quantClauseNV := by
  letI expN := expanded StdT
  change ℕ ⊧ₘ quantClauseNV
  have h := stdT_clauses.allQ
  simp [models_iff, expN, quantClauseNV, allGraph, instGraph, freeInDef, subProg,
    Program.allQ, Program.tag, Code.allQ] at h ⊢
  intro v p hs
  intros
  exact h v p hs

theorem models_clauseSentenceNV : (expanded StdT).toStruc ⊧ clauseSentenceNV := by
  obtain ⟨a, n, c⟩ := clause_parts
  letI := expanded StdT
  change (ℕ ⊧ₘ atomClause) ∧ (ℕ ⊧ₘ negClause) ∧ (ℕ ⊧ₘ conjClause) ∧ (ℕ ⊧ₘ quantClauseNV)
  exact ⟨a, n, c, models_quantClauseNV⟩

theorem models_termClauseSentence : (expanded StdT).toStruc ⊧ termClauseSentence := by
  obtain ⟨a, n, c⟩ := clause_parts
  have q := models_termQuantClause.mpr stdT_termClauses.allQ
  letI := expanded StdT
  change (ℕ ⊧ₘ atomClause) ∧ (ℕ ⊧ₘ negClause) ∧ (ℕ ⊧ₘ conjClause) ∧ (ℕ ⊧ₘ termQuantClause)
  exact ⟨a, n, c, q⟩

theorem models_termClauseSentenceNV : (expanded StdT).toStruc ⊧ termClauseSentenceNV := by
  obtain ⟨a, n, c⟩ := clause_parts
  have q := models_termQuantClauseNV.mpr stdT_termClauses.nv.allQ
  letI := expanded StdT
  change (ℕ ⊧ₘ atomClause) ∧ (ℕ ⊧ₘ negClause) ∧ (ℕ ⊧ₘ conjClause) ∧ (ℕ ⊧ₘ termQuantClauseNV)
  exact ⟨a, n, c, q⟩

theorem stdT_aeq : AEq StdT := AEq_of_thetaInduction stdT_clauses.toAtomBool stdT_thetaInduction

theorem models_aeqAx : (expanded StdT).toStruc ⊧ aeqSentence := models_aeqSentence.mpr stdT_aeq
theorem models_reqAx : (expanded StdT).toStruc ⊧ reqSentence :=
  models_reqSentence.mpr (REq_of_AEq stdT_clauses.toAtomBool stdT_sndH stdT_aeq)

/-! ### The round-3 theories -/

/-- G9: `CbaseNV`, `CTminusNV`, `CSndNV`, `CIndNV`, `CTSndNV`, `CT0NV`. -/
theorem models_CbaseNV : (expanded StdT).toStruc ⊧* CbaseNV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CbaseNV
  exact ModelsTheory.add_iff.mpr ⟨models_PAL, models_singleton models_clauseSentenceNV⟩

theorem models_CTminusNV : (expanded StdT).toStruc ⊧* CTminusNV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CTminusNV
  exact ModelsTheory.add_iff.mpr ⟨models_CbaseNV, models_singleton models_typingAx⟩

theorem models_CSndNV : (expanded StdT).toStruc ⊧* CSndNV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CSndNV
  exact ModelsTheory.add_iff.mpr ⟨models_CbaseNV, models_singleton models_sndHAx⟩

theorem models_CIndNV : (expanded StdT).toStruc ⊧* CIndNV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CIndNV
  exact ModelsTheory.add_iff.mpr ⟨models_CbaseNV, models_inductionTs⟩

theorem models_CTSndNV : (expanded StdT).toStruc ⊧* CTSndNV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CTSndNV
  exact ModelsTheory.add_iff.mpr ⟨models_CTminusNV, models_singleton models_sndHAx⟩

theorem models_CT0NV : (expanded StdT).toStruc ⊧* CT0NV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CT0NV
  exact ModelsTheory.add_iff.mpr ⟨models_CTminusNV, models_inductionRaw⟩

/-- Proposition 3.3: `BoolBase`, `BPRef`, `BInd`. -/
theorem models_BoolBase : (expanded StdT).toStruc ⊧* BoolBase := by
  letI := expanded StdT
  change ℕ ⊧ₘ* BoolBase
  exact ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr
    ⟨models_PAL, models_singleton clause_parts.2.1⟩, models_singleton clause_parts.2.2⟩,
    models_singleton models_typingAx⟩

theorem models_BPRef : (expanded StdT).toStruc ⊧* BPRef := by
  letI := expanded StdT
  change ℕ ⊧ₘ* BPRef
  exact ModelsTheory.add_iff.mpr ⟨models_BoolBase, models_singleton models_propRefHAx⟩

theorem models_BInd : (expanded StdT).toStruc ⊧* BInd := by
  letI := expanded StdT
  change ℕ ⊧ₘ* BInd
  exact ModelsTheory.add_iff.mpr ⟨models_BoolBase, models_inductionRaw⟩

/-- Theorem 4.1: the term theories, with the full and with the nonvacuous clauses. -/
theorem models_CTtermMinus : (expanded StdT).toStruc ⊧* CTtermMinus := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CTtermMinus
  exact ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr
    ⟨models_PAL, models_singleton models_termClauseSentence⟩, models_singleton models_typingAx⟩

theorem models_CTtermA : (expanded StdT).toStruc ⊧* CTtermA := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CTtermA
  exact ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr
    ⟨models_CTtermMinus, models_singleton models_sndHAx⟩, models_singleton models_aeqAx⟩

theorem models_CTtermR : (expanded StdT).toStruc ⊧* CTtermR := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CTtermR
  exact ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr
    ⟨models_CTtermMinus, models_singleton models_sndHAx⟩, models_singleton models_reqAx⟩

theorem models_CT0term : (expanded StdT).toStruc ⊧* CT0term := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CT0term
  exact ModelsTheory.add_iff.mpr ⟨models_CTtermMinus, models_inductionRaw⟩

theorem models_CTtermMinusNV : (expanded StdT).toStruc ⊧* CTtermMinusNV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CTtermMinusNV
  exact ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr
    ⟨models_PAL, models_singleton models_termClauseSentenceNV⟩, models_singleton models_typingAx⟩

theorem models_CTtermANV : (expanded StdT).toStruc ⊧* CTtermANV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CTtermANV
  exact ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr
    ⟨models_CTtermMinusNV, models_singleton models_sndHAx⟩, models_singleton models_aeqAx⟩

theorem models_CTtermRNV : (expanded StdT).toStruc ⊧* CTtermRNV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CTtermRNV
  exact ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr
    ⟨models_CTtermMinusNV, models_singleton models_sndHAx⟩, models_singleton models_reqAx⟩

theorem models_CT0termNV : (expanded StdT).toStruc ⊧* CT0termNV := by
  letI := expanded StdT
  change ℕ ⊧ₘ* CT0termNV
  exact ModelsTheory.add_iff.mpr ⟨models_CTtermMinusNV, models_inductionRaw⟩

/-! ### Consistency, by Foundation's soundness theorem -/

theorem consistent_CT0NV : Entailment.Consistent CT0NV := consistent_of_satidfiable ⟨_, models_CT0NV⟩
theorem consistent_CIndNV : Entailment.Consistent CIndNV := consistent_of_satidfiable ⟨_, models_CIndNV⟩
theorem consistent_CSndNV : Entailment.Consistent CSndNV := consistent_of_satidfiable ⟨_, models_CSndNV⟩
theorem consistent_CTSndNV : Entailment.Consistent CTSndNV :=
  consistent_of_satidfiable ⟨_, models_CTSndNV⟩
theorem consistent_BPRef : Entailment.Consistent BPRef := consistent_of_satidfiable ⟨_, models_BPRef⟩
theorem consistent_BInd : Entailment.Consistent BInd := consistent_of_satidfiable ⟨_, models_BInd⟩
theorem consistent_CTtermA : Entailment.Consistent CTtermA := consistent_of_satidfiable ⟨_, models_CTtermA⟩
theorem consistent_CTtermR : Entailment.Consistent CTtermR := consistent_of_satidfiable ⟨_, models_CTtermR⟩
theorem consistent_CT0term : Entailment.Consistent CT0term := consistent_of_satidfiable ⟨_, models_CT0term⟩
theorem consistent_CTtermANV : Entailment.Consistent CTtermANV :=
  consistent_of_satidfiable ⟨_, models_CTtermANV⟩
theorem consistent_CTtermRNV : Entailment.Consistent CTtermRNV :=
  consistent_of_satidfiable ⟨_, models_CTtermRNV⟩
theorem consistent_CT0termNV : Entailment.Consistent CT0termNV :=
  consistent_of_satidfiable ⟨_, models_CT0termNV⟩

end PropSnd.Hilbert.Standard3
