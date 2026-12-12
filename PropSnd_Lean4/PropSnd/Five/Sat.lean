import PropSnd.Five.Clauses
import PropSnd.Witness.Satisfaction

/-!
# Round 7 (R7-c, satisfaction): `CS⁻` across the two presentations (model level)

Paper 3, §"Truth and satisfaction": "`D(φ, α)` … is false unless `φ` is an arithmetical
formula and `α` is an assignment with domain exactly `FV(φ)`. Assignments are coded
canonically, listing their values in order of variable index. At an equality compare the
term values under `α`. At negation keep `α`, and at a binary connective restrict it to the
free variables of each child. At `Qv θ`, assign a value `a` to `v` and restrict the extended
assignment to `FV(θ)`, taking some `a` or all `a` according to `Q`. These clauses also apply
to vacuous binders. They govern every internal formula."

* `CSClauses5 D`: these clauses for the five-symbol codes (`=, ¬, ∧, ∨, ∃, ∀`), with the
  five-symbol free-variable list `fvl5` and legality `Legal5`; environments, restriction
  `restr`, extension `concat _ ⟪v, a⟫` and term values `tvalE` are the round-6 operations
  (they act on terms and lists only, which the two presentations share).
* **Direction 1** (`satEmbed_clauses`): from a five-symbol `CS⁻` predicate `D`,
  `satEmbed D f α = D(ι f, α)` satisfies the three-symbol clauses `CSClauses`.
* **Direction 2** (`satExpand_clauses5`): from a three-symbol `CS⁻` predicate `D`,
  `satExpand D e α = D(τ e, α)` satisfies `CSClauses5`. At `∨` and `∃` the clause comes
  from the three-symbol clauses at the nodes of `¬(¬τφ ∧ ¬τψ)` and `¬∀v ¬τθ`.
The assignment is the same list of values in both presentations because the canonical
free-variable lists agree (`fvl5_embed`, `fvl5_expand`); illegal pairs stay illegal
(`legal5_embed`, `legal5_iff_expand`). The clauses hold for every internal formula, every
internal assignment (any internal length) and vacuous binders. No REG, no induction
involving `D`.
-/

namespace PropSnd.Five
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The clauses of five-symbol `CS⁻` for a binary predicate `D(φ, α)`, canonical assignments. -/
structure CSClauses5 (D : V → V → Prop) : Prop where
  legal : ∀ f α, D f α → Legal5 f α
  atom : ∀ a b α, Legal5 (eqn5 a b) α →
    (D (eqn5 a b) α ↔ tvalE (zipEnv (fvl5 (eqn5 a b)) α) a = tvalE (zipEnv (fvl5 (eqn5 a b)) α) b)
  neg : ∀ p α, Legal5 (neg5 p) α → (D (neg5 p) α ↔ ¬ D p α)
  and : ∀ p q α, Legal5 (and5 p q) α →
    (D (and5 p q) α ↔ D p (Witness.restr (zipEnv (fvl5 (and5 p q)) α) (fvl5 p)) ∧
      D q (Witness.restr (zipEnv (fvl5 (and5 p q)) α) (fvl5 q)))
  or : ∀ p q α, Legal5 (or5 p q) α →
    (D (or5 p q) α ↔ D p (Witness.restr (zipEnv (fvl5 (or5 p q)) α) (fvl5 p)) ∨
      D q (Witness.restr (zipEnv (fvl5 (or5 p q)) α) (fvl5 q)))
  allQ : ∀ v p α, Legal5 (allQ5 v p) α →
    (D (allQ5 v p) α ↔ ∀ a, D p (Witness.restr (concat (zipEnv (fvl5 (allQ5 v p)) α) ⟪v, a⟫) (fvl5 p)))
  exQ : ∀ v p α, Legal5 (exQ5 v p) α →
    (D (exQ5 v p) α ↔ ∃ a, D p (Witness.restr (concat (zipEnv (fvl5 (exQ5 v p)) α) ⟪v, a⟫) (fvl5 p)))

/-! ### Assignments under the conversions

The canonical assignment of a formula is a list of values indexed by its canonical
free-variable list; environments, restriction and extension act on lists only. Since `ι` and
`τ` preserve the canonical free-variable lists (`fvl5_embed`, `fvl5_expand`), every one of
these operations is unchanged by a change of presentation. -/

theorem env_embed (f α : V) : zipEnv (fvl5 (embed f)) α = zipEnv (fvl f) α := by rw [fvl5_embed]
theorem env_expand (e α : V) : zipEnv (fvl (expand e)) α = zipEnv (fvl5 e) α := by rw [fvl5_expand]
/-- Restriction of an environment to the free variables of a formula. -/
theorem restr_embed (env f : V) : Witness.restr env (fvl5 (embed f)) = Witness.restr env (fvl f) := by
  rw [fvl5_embed]
theorem restr_expand (env e : V) : Witness.restr env (fvl (expand e)) = Witness.restr env (fvl5 e) := by
  rw [fvl5_expand]
/-- Extension by `v ↦ a` followed by restriction (the quantifier step). -/
theorem restr_ext_embed (env v a f : V) :
    Witness.restr (concat env ⟪v, a⟫) (fvl5 (embed f)) = Witness.restr (concat env ⟪v, a⟫) (fvl f) :=
  restr_embed _ f
theorem restr_ext_expand (env v a e : V) :
    Witness.restr (concat env ⟪v, a⟫) (fvl (expand e)) = Witness.restr (concat env ⟪v, a⟫) (fvl5 e) :=
  restr_expand _ e
/-- Closing a formula by an assignment (`c(φ, α)`) commutes with both conversions. -/
theorem close_embed (f α : V) : close5 (embed f) α = embed (close f α) := (embed_close f α).symm
theorem close_expand (e α : V) : close (expand e) α = expand (close5 e α) := (expand_close5 e α).symm

/-! ### Direction 1: five-symbol satisfaction gives three-symbol satisfaction -/

/-- `D₃(φ, α) = D(ι φ, α)`. -/
def satEmbed (D : V → V → Prop) (f α : V) : Prop := D (embed f) α

theorem satEmbed_clauses {D : V → V → Prop} (cs : CSClauses5 D) : CSClauses (satEmbed D) where
  legal f α h := (legal5_embed f α).mp (cs.legal _ _ h)
  atom a b α h := by
    have h5 : Legal5 (eqn5 a b) α := by rw [← embed_eqn, legal5_embed]; exact h
    unfold satEmbed; rw [embed_eqn, cs.atom a b α h5, ← embed_eqn, fvl5_embed]
  neg p α h := by
    have h5 : Legal5 (neg5 (embed p)) α := by rw [← embed_neg, legal5_embed]; exact h
    unfold satEmbed; rw [embed_neg, cs.neg _ α h5]
  and p q α h := by
    have h5 : Legal5 (and5 (embed p) (embed q)) α := by rw [← embed_and, legal5_embed]; exact h
    unfold satEmbed; rw [embed_and, cs.and _ _ α h5, ← embed_and, fvl5_embed, fvl5_embed, fvl5_embed]
  allQ v p α h := by
    have h5 : Legal5 (allQ5 v (embed p)) α := by rw [← embed_allQ, legal5_embed]; exact h
    unfold satEmbed; rw [embed_allQ, cs.allQ _ _ α h5, ← embed_allQ, fvl5_embed, fvl5_embed]

/-! ### Direction 2: three-symbol satisfaction gives five-symbol satisfaction -/

/-- `D₅(φ, α) = D(τ φ, α)`. -/
def satExpand (D : V → V → Prop) (e α : V) : Prop := D (expand e) α

theorem satExpand_clauses5 {D : V → V → Prop} (cs : CSClauses D) : CSClauses5 (satExpand D) where
  legal e α h := (legal5_iff_expand e α).mpr (cs.legal _ _ h)
  atom a b α h := by
    have h3 : Legal (eqn a b) α := by rw [← expand_eqn5, ← legal5_iff_expand]; exact h
    unfold satExpand; rw [expand_eqn5, cs.atom a b α h3, fvl5_expand, expand_eqn5]
  neg p α h := by
    have h3 : Legal (Code.neg (expand p)) α := by rw [← expand_neg5, ← legal5_iff_expand]; exact h
    unfold satExpand; rw [expand_neg5, cs.neg _ α h3]
  and p q α h := by
    have h3 : Legal (Code.and (expand p) (expand q)) α := by rw [← expand_and5, ← legal5_iff_expand]; exact h
    unfold satExpand; rw [expand_and5, cs.and _ _ α h3, fvl5_expand (and5 p q), expand_and5, fvl5_expand p,
      fvl5_expand q]
  or p q α h := by
    have h3 : Legal (Code.neg (Code.and (Code.neg (expand p)) (Code.neg (expand q)))) α := by
      rw [← expand_or5, ← legal5_iff_expand]; exact h
    have h3' := (legal_neg_iff _ α).mp h3
    unfold satExpand
    rw [expand_or5, cs.neg _ α h3, cs.and _ _ α h3', cs.neg _ _ (legal_restr _ _), cs.neg _ _ (legal_restr _ _),
      fvl5_expand (or5 p q), expand_or5, fvl_neg, fvl_neg, fvl_neg, fvl5_expand p, fvl5_expand q]
    constructor
    · intro H
      by_cases h1 : D (expand p) (Witness.restr (zipEnv (fvl (Code.and (Code.neg (expand p)) (Code.neg (expand q)))) α)
          (fvl (expand p)))
      · exact Or.inl h1
      · by_cases h2 : D (expand q) (Witness.restr (zipEnv (fvl (Code.and (Code.neg (expand p)) (Code.neg (expand q)))) α)
            (fvl (expand q)))
        · exact Or.inr h2
        · exact (H ⟨h1, h2⟩).elim
    · rintro (H | H) ⟨h1, h2⟩
      · exact h1 H
      · exact h2 H
  allQ v p α h := by
    have h3 : Legal (allQ v (expand p)) α := by rw [← expand_allQ5, ← legal5_iff_expand]; exact h
    unfold satExpand; rw [expand_allQ5, cs.allQ _ _ α h3, fvl5_expand (allQ5 v p), expand_allQ5, fvl5_expand p]
  exQ v p α h := by
    have h3 : Legal (Code.neg (allQ v (Code.neg (expand p)))) α := by
      rw [← expand_exQ5, ← legal5_iff_expand]; exact h
    have h3' := (legal_neg_iff _ α).mp h3
    unfold satExpand
    rw [expand_exQ5, cs.neg _ α h3, cs.allQ _ _ α h3', fvl5_expand (exQ5 v p), expand_exQ5, fvl_neg, fvl_neg,
      fvl5_expand p]
    simp only [not_forall]
    refine exists_congr fun a => ?_
    rw [cs.neg _ _ ((legal_neg_iff _ _).mpr (legal_restr _ _)), not_not]

end PropSnd.Five
