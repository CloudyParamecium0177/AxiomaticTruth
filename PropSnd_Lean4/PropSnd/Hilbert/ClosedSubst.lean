import PropSnd.Hilbert.Standard

/-!
# Round 4: single substitutions of closed terms

This file is new in round 4. It proves, in every model of PA, the syntactic facts
about the project's single substitution `replace x t f` that both the standard-model
check of the round-3 term theories and the internal simultaneous substitution use.
All codes may be nonstandard.

* `sentInstanceTerm`: if `∀v θ` is a sentence and `t` is a closed term, `θ[t/v]` is a
  sentence (the round-1 `sentInstance` is the numeral case).
* `replaceTerm_comm`, `replace_comm`: substitutions of closed terms for distinct
  variables commute.
* `value_replaceTerm_congr`: the value of `u[t/v]` depends on `t` only through the
  value of `t`.
* `replace_replace_same`: substituting again for a variable already replaced by a
  closed term changes nothing.
-/

namespace PropSnd.Hilbert.Subst
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem four_inj {a b : V} : a*4 = b*4 ↔ a = b :=
  mul_left_inj' (by exact_mod_cast (by decide : (4:Nat) ≠ 0))

private theorem lt_succT (u : V) : u < succ u := by simpa [succ] using tag_lt u 2 (by decide)
private theorem lt_addL (u w : V) : u < Code.add u w :=
  (le_pair_left _ _).trans_lt (by simpa [Code.add] using tag_lt ⟪u, w⟫ 3 (by decide))
private theorem lt_addR (u w : V) : w < Code.add u w :=
  (le_pair_right _ _).trans_lt (by simpa [Code.add] using tag_lt ⟪u, w⟫ 3 (by decide))
private theorem lt_mulL (u w : V) : u < Code.mul u w :=
  (le_pair_left _ _).trans_lt (by simpa [Code.mul] using tag_lt ⟪u, w⟫ 4 (by decide))
private theorem lt_mulR (u w : V) : w < Code.mul u w :=
  (le_pair_right _ _).trans_lt (by simpa [Code.mul] using tag_lt ⟪u, w⟫ 4 (by decide))
private theorem lt_negF (p : V) : p < Code.neg p := by simpa [Code.neg] using tag_lt p 1 (by decide)
private theorem lt_andL (p q : V) : p < Code.and p q :=
  (le_pair_left _ _).trans_lt (by simpa [Code.and] using tag_lt ⟪p, q⟫ 2 (by decide))
private theorem lt_andR (p q : V) : q < Code.and p q :=
  (le_pair_right _ _).trans_lt (by simpa [Code.and] using tag_lt ⟪p, q⟫ 2 (by decide))
private theorem lt_allQF (y p : V) : p < Code.allQ y p :=
  (le_pair_right _ _).trans_lt (by simpa [Code.allQ] using tag_lt ⟪y, p⟫ 3 (by decide))

/-! ### Sentence instances for closed terms -/

private theorem avoids_term {t : V} (ht : ClosedTerm t) (f : V) : ∀ x v : V,
    x = v ∨ replaceTerm x 0 f = f →
    replaceTerm x 0 (replaceTerm v t f) = replaceTerm v t f := by
  apply paStrong (P := fun f : V => ∀ x v, x = v ∨ replaceTerm x 0 f = f →
    replaceTerm x 0 (replaceTerm v t f) = replaceTerm v t f)
  · arith_def
  intro f ih x v h
  rcases termCases f with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp
  · by_cases e : y = v
    · subst e; simp only [sub_variableTerm, if_true]; exact ht x 0
    · rw [sub_variableTerm, if_neg e]
      rcases h with rfl | h
      · simp [e]
      · exact h
  · rw [sub_succ] at h
    simp only [succ, add_left_inj, four_inj] at h
    simp only [sub_succ, ih u (lt_succT u) x v h]
  · rw [Code.sub_add] at h
    simp only [Code.add, add_left_inj, four_inj, pair_ext_iff] at h
    simp only [Code.sub_add, ih u (lt_addL u w) x v (h.imp_right And.left),
      ih w (lt_addR u w) x v (h.imp_right And.right)]
  · rw [Code.sub_mul] at h
    simp only [Code.mul, add_left_inj, four_inj, pair_ext_iff] at h
    simp only [Code.sub_mul, ih u (lt_mulL u w) x v (h.imp_right And.left),
      ih w (lt_mulR u w) x v (h.imp_right And.right)]

private theorem avoids_formula {t : V} (ht : ClosedTerm t) (f : V) : ∀ x v : V,
    x = v ∨ replace x 0 f = f → replace x 0 (replace v t f) = replace v t f := by
  apply paStrong (P := fun f : V => ∀ x v, x = v ∨ replace x 0 f = f →
    replace x 0 (replace v t f) = replace v t f)
  · arith_def
  intro f ih x v h
  rcases formulaCases f with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · rw [sub_eqn] at h
    simp only [eqn, four_inj, pair_ext_iff] at h
    simp only [sub_eqn, avoids_term ht a x v (h.imp_right And.left),
      avoids_term ht b x v (h.imp_right And.right)]
  · rw [Code.sub_neg] at h
    simp only [Code.neg, add_left_inj, four_inj] at h
    simp only [Code.sub_neg, ih p (lt_negF p) x v h]
  · rw [sub_and] at h
    simp only [Code.and, add_left_inj, four_inj, pair_ext_iff] at h
    simp only [sub_and, ih p (lt_andL p q) x v (h.imp_right And.left),
      ih q (lt_andR p q) x v (h.imp_right And.right)]
  · by_cases ey : y = v
    · rw [sub_allQ, if_pos ey]
      rcases h with rfl | h
      · simp [ey]
      · exact h
    · rw [sub_allQ, if_neg ey]
      by_cases ex : y = x
      · simp [ex]
      · rw [sub_allQ, if_neg ex] at h
        simp only [Code.allQ, add_left_inj, four_inj, pair_ext_iff, true_and] at h
        simp [ex, ih p (lt_allQF y p) x v h]

/-- If `∀v θ` is a sentence and `t` is a closed term, then `θ[t/v]` is a sentence. -/
theorem sentInstanceTerm {v f t : V} (h : Sent (Code.allQ v f)) (ht : ClosedTerm t) :
    Sent (replace v t f) := by
  apply (sent_iff_bounded _).mpr
  intro x _
  apply avoids_formula ht
  by_cases e : v = x
  · exact Or.inl e.symm
  · have hx := h x 0
    rw [sub_allQ, if_neg e] at hx
    exact Or.inr (by simpa only [Code.allQ, add_left_inj, four_inj, pair_ext_iff, true_and] using hx)

/-! ### Commutation of closed substitutions for distinct variables -/

/-- `u[t/v][s/x] = u[s/x][t/v]` for closed `s, t` and `x ≠ v` (terms). -/
theorem replaceTerm_comm {x v s t : V} (hxv : x ≠ v) (hs : ClosedTerm s) (ht : ClosedTerm t) :
    ∀ u, replaceTerm x s (replaceTerm v t u) = replaceTerm v t (replaceTerm x s u) := by
  apply paStrong
  · arith_def
  intro u ih
  rcases termCases u with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp
  · by_cases e1 : y = v
    · subst e1; simp [Ne.symm hxv, ht x s]
    · by_cases e2 : y = x
      · subst e2; simp [hxv, hs v t]
      · simp [e1, e2]
  · simp [ih u (lt_succT u)]
  · simp [ih u (lt_addL u w), ih w (lt_addR u w)]
  · simp [ih u (lt_mulL u w), ih w (lt_mulR u w)]

/-- `θ[t/v][s/x] = θ[s/x][t/v]` for closed `s, t` and `x ≠ v`. -/
theorem replace_comm {x v s t : V} (hxv : x ≠ v) (hs : ClosedTerm s) (ht : ClosedTerm t) :
    ∀ p, replace x s (replace v t p) = replace v t (replace x s p) := by
  apply paStrong
  · arith_def
  intro p ih
  rcases formulaCases p with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · simp [replaceTerm_comm hxv hs ht]
  · simp [ih p (lt_negF p)]
  · simp [ih p (lt_andL p q), ih q (lt_andR p q)]
  · by_cases e1 : y = v
    · subst e1; simp [Ne.symm hxv]
    · by_cases e2 : y = x
      · subst e2; simp [hxv]
      · simp [e1, e2, ih p (lt_allQF y p)]

/-! ### Values -/

/-- The value of `u[t/v]` depends on `t` only through its value. -/
theorem value_replaceTerm_congr {v t t' : V} (h : value t = value t') :
    ∀ u, value (replaceTerm v t u) = value (replaceTerm v t' u) := by
  apply paStrong
  · arith_def
  intro u ih
  rcases termCases u with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp
  · by_cases e : y = v <;> simp [e, h]
  · simp [ih u (lt_succT u)]
  · simp [ih u (lt_addL u w), ih w (lt_addR u w)]
  · simp [ih u (lt_mulL u w), ih w (lt_mulR u w)]

/-! ### Idempotence and absence of free occurrences -/

/-- After replacing `v` by a closed term, replacing `v` again changes nothing (terms). -/
theorem replaceTerm_replaceTerm_same {v t : V} (ht : ClosedTerm t) (r : V) :
    ∀ u, replaceTerm v r (replaceTerm v t u) = replaceTerm v t u := by
  apply paStrong
  · arith_def
  intro u ih
  rcases termCases u with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp
  · by_cases e : y = v
    · subst e; simp [ht y r]
    · simp [e]
  · simp [ih u (lt_succT u)]
  · simp [ih u (lt_addL u w), ih w (lt_addR u w)]
  · simp [ih u (lt_mulL u w), ih w (lt_mulR u w)]

/-- After replacing `v` by a closed term, replacing `v` again changes nothing. -/
theorem replace_replace_same {v t : V} (ht : ClosedTerm t) (r : V) :
    ∀ p, replace v r (replace v t p) = replace v t p := by
  apply paStrong
  · arith_def
  intro p ih
  rcases formulaCases p with ⟨a, b, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · simp [replaceTerm_replaceTerm_same ht]
  · simp [ih p (lt_negF p)]
  · simp [ih p (lt_andL p q), ih q (lt_andR p q)]
  · by_cases e : y = v
    · subst e; simp
    · simp [e, ih p (lt_allQF y p)]

end PropSnd.Hilbert.Subst
