import PropSnd.Hilbert.PolyProofs
import PropSnd.Hilbert.General
import PropSnd.Hilbert.NonVacuous

/-!
# Round 3: the truth conditions of §4 (model level)

`TermClauses T`: the value clause for closed equations, the Boolean clauses, and
the quantifier clause over all closed terms,
`Sent(∀v θ) → (T(∀v θ) ↔ ∀t (ClTerm(t) → T(θ[t/v])))`, vacuous quantification
included (the clauses of `CT⁻_term` without typing). `TermClausesNV T`: the same
with the quantifier clause restricted to nonvacuous quantification (`FreeIn v θ`);
`TermClauses.nv` shows it is weaker.

The principles, for internal lists of any length:

* `AEq T` (`A_=`, display (poly-Aeq)): for every list `s⃗` of closed terms of
  length `m > 0` and every closed term `r`, if `val(s_i) = val(r)` for all `i < m`,
  then `T(L(s⃗, r))`;
* `REq T` (`R_=`, display (poly-Req)): for all lists `s⃗, t⃗` of closed terms of
  the same length `m > 0` and closed terms `r, r'`, if `val(s_i) = val(t_i)` for all
  `i < m` and `val(r) = val(r')`, then `T(L(s⃗, r)) ↔ T(L(t⃗, r'))`.

Results:

* `selection_truth`: display (poly-selection-truth);
* `od_poly`: display (poly-outer), the exact truth condition of the polynomial
  outer disjunction, from `TermClausesNV`, `Snd` and `A_=`; its two quantifier
  instances are nonvacuous (`freeIn_polyBody`, `freeIn_boundEq_closed`);
* `inductionRaw_of_AEq`: `IΔ₀(T)` from these and typing (Lemma 3.1, generalized
  form, for the polynomial apparatus);
* `REq_of_AEq`, `AEq_of_REq`: the two principles are equivalent over the value
  and Boolean clauses and `Snd` (restricted regularity);
* `AEq_of_thetaInduction`: the converse, from the Θ-instances of bounded truth
  induction (the round-2 β-table reading), with the value and Boolean clauses.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The clauses of `CT⁻_term` without typing. -/
structure TermClauses (T : V → Prop) : Prop extends AtomBool T where
  allQ : ∀ v f, Sent (allQ v f) → (T (allQ v f) ↔ ∀ t, Code.ClosedTerm t → T (replace v t f))

/-- The clauses of `CT⁻_term` with the quantifier clause restricted to nonvacuous
quantification (`FreeIn v θ`), as at the end of §4 of the paper. -/
structure TermClausesNV (T : V → Prop) : Prop extends AtomBool T where
  allQ : ∀ v f, Sent (allQ v f) → FreeIn v f →
    (T (allQ v f) ↔ ∀ t, Code.ClosedTerm t → T (replace v t f))

/-- The full clauses contain the nonvacuous ones. -/
theorem TermClauses.nv {T : V → Prop} (cl : TermClauses T) : TermClausesNV T :=
  ⟨cl.toAtomBool, fun v f h _ => cl.allQ v f h⟩

/-- The quantifier `∃1` of `t < b̄` is not vacuous, for every closed term `t`. -/
theorem freeIn_boundEq_closed {t : V} (ht : Code.ClosedTerm t) (b : V) : FreeIn 1 (boundEq t b) := by
  refine ⟨num 1, fun e => ?_⟩
  rw [Poly.sub_boundEq' ht] at e
  unfold boundEq at e
  exact num_one_ne_variableTerm 1 (succ_inj (add_inj (eqn_inj e).1).2)

/-- The quantifier `∃0` of the polynomial selector `D(σ) = ∃0 body(σ)` is not vacuous. -/
theorem freeIn_polyBody {σ : V} (hσ : SentSeq σ) : FreeIn 0 (Poly.body σ) := by
  refine ⟨num 1, fun e => ?_⟩
  rw [Poly.sub_body hσ] at e
  unfold Poly.body bound boundEq at e
  exact num_one_ne_variableTerm 0 (add_inj (eqn_inj (exQ_inj (and_inj e).1).2).1).1

namespace TermClausesNV
variable {T : V → Prop} (cl : TermClausesNV T)
include cl

theorem existential {v f : V} (h : Only v f) (free : FreeIn v f)
    (instClosed : ∀ t, Code.ClosedTerm t → Sent (replace v t f)) :
    T (exQ v f) ↔ ∃ t, Code.ClosedTerm t ∧ T (replace v t f) := by
  unfold exQ
  rw [cl.neg _ (sent_all (only_neg h)), cl.allQ _ _ (sent_all (only_neg h)) (freeIn_neg free)]
  constructor
  · intro hn
    by_contra none
    apply hn
    intro t ht
    rw [Code.sub_neg, cl.neg _ (instClosed t ht)]
    exact fun h => none ⟨t, ht, h⟩
  · rintro ⟨t, ht, h⟩ hall
    have := hall t ht
    rw [Code.sub_neg, cl.neg _ (instClosed t ht)] at this
    exact this h

/-- `T(t < b̄) ↔ val(t) < b` for every closed term `t`. -/
theorem bound_correct {t : V} (ht : Code.ClosedTerm t) (b : V) : T (bound t b) ↔ value t < b := by
  rw [bound, cl.existential (Poly.bound_only' ht b) (freeIn_boundEq_closed ht b)
    (fun u hu => by rw [Poly.sub_boundEq' ht]; intro x r; simp [ht x r, hu x r])]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [Poly.sub_boundEq' ht, cl.atom _ _ (fun x r => by simp [ht x r, hu x r]) (num_closed _)] at h
    simp only [val_add, val_succ, val_num] at h
    rw [← h]; exact lt_add_of_pos_right (value t) (by simp)
  · intro h
    obtain ⟨j, e⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr h)
    refine ⟨num j, num_closed j, ?_⟩
    rw [Poly.sub_boundEq' ht, cl.atom _ _ (fun x r => by simp [ht x r]) (num_closed _)]
    simp only [val_add, val_succ, val_num]
    rw [e]; ac_rfl

end TermClausesNV

namespace Poly

/-- `A_=` (display (poly-Aeq)), for internal lists of any length `m > 0`. -/
def AEq (T : V → Prop) : Prop :=
  ∀ s r : V, 0 < len s → (∀ i < len s, Code.ClosedTerm (nth s i)) → Code.ClosedTerm r →
    (∀ i < len s, value (nth s i) = value r) → T (Lc s r)

/-- `R_=` (display (poly-Req)): restricted simultaneous regularity for internal
tuples of any length `m > 0`. -/
def REq (T : V → Prop) : Prop :=
  ∀ s s' r r' : V, 0 < len s → len s' = len s →
    (∀ i < len s, Code.ClosedTerm (nth s i)) → (∀ i < len s, Code.ClosedTerm (nth s' i)) →
    Code.ClosedTerm r → Code.ClosedTerm r' →
    (∀ i < len s, value (nth s i) = value (nth s' i)) → value r = value r' →
    (T (Lc s r) ↔ T (Lc s' r'))

variable {T : V → Prop}

/-- (poly-conjunction-correctness): over the value and Boolean clauses, `Snd` and
`A_=` give `T(L(s⃗, r)) ↔ ∀ i<m, val(s_i) = val(r)`. -/
theorem conj_correct (cl : AtomBool T) (snd : SndH T) (aeq : AEq T) {s r : V} (hm : 0 < len s)
    (hs : ∀ i < len s, Code.ClosedTerm (nth s i)) (hr : Code.ClosedTerm r) :
    T (Lc s r) ↔ ∀ i < len s, value (nth s i) = value r := by
  refine ⟨fun h i hi => ?_, aeq s r hm hs hr⟩
  have sL := sent_Lc hs hr
  have sE := sent_eqEntry hs hr hi
  have := snd _ (sentImp _ _ sL sE) (proj_Lc (Γ := (0 : V)) hs hr hi)
  exact (cl.atom _ _ (hs i hi) hr).mp ((cl.impl sL sE).mp this h)

theorem REq_of_AEq (cl : AtomBool T) (snd : SndH T) (aeq : AEq T) : REq T := by
  intro s s' r r' hm hlen hs hs' hr hr' hv hrv
  have hm' : 0 < len s' := hlen ▸ hm
  have hs'' : ∀ i < len s', Code.ClosedTerm (nth s' i) := fun i hi => hs' i (hlen ▸ hi)
  rw [conj_correct cl snd aeq hm hs hr, conj_correct cl snd aeq hm' hs'' hr', hlen]
  constructor
  · intro h i hi; rw [← hv i hi, h i hi, hrv]
  · intro h i hi; rw [hv i hi, h i hi, hrv]

theorem AEq_of_REq (cl : AtomBool T) (snd : SndH T) (req : REq T) : AEq T := by
  intro s r hm hs hr hv
  set a := value r
  have hlen : len (constList (len s) (num a)) = len s := len_constList _ _
  have sE : Sent (Code.eqn (num a) (num a) : V) := fun x u => by simp
  have cl' := closed_constList (len s) a
  have sL : Sent (Lc (constList (len s) (num a)) (num a)) := sent_Lc cl' (num_closed a)
  have tE : T (Code.eqn (num a) (num a)) := (cl.atom _ _ (num_closed a) (num_closed a)).mpr rfl
  have tL : T (Lc (constList (len s) (num a)) (num a)) :=
    (cl.impl sE sL).mp (snd _ (sentImp _ _ sE sL) (repeat_Lc (Γ := (0 : V)) hm a)) tE
  refine (req s (constList (len s) (num a)) r (num a) hm hlen hs
    (fun i hi => cl' i (hlen.symm ▸ hi)) hr (num_closed a) (fun i hi => ?_) (by simp [a])).mpr tL
  rw [nth_constList hi, val_num, hv i hi]

/-! ### The selection truth and the outer disjunction -/

theorem selection_truth (cl : AtomBool T) (snd : SndH T) (aeq : AEq T) {σ t : V}
    (hσ : SentSeq σ) (ht : Code.ClosedTerm t) (ha : value t < len σ) :
    T (Csel σ t) ↔ T (nth σ (value t)) := by
  set a := value t
  set b := len σ with hb
  have sB := sent_Bsel b ht a
  have sEa := sent_E b a ht
  have tB : T (Bsel b t a) := by
    by_cases one : b - 1 = 0
    · have : len (wl b t a) = 0 := by rw [len_wl, one]
      rw [Bsel, Lc_eq, if_pos this]; exact cl.atomTrue
    · apply aeq _ _ (by rw [len_wl]; exact pos_iff_ne_zero.mpr one) (closed_wl b ht a) (closed_R b ht)
      intro j hj
      rw [len_wl] at hj
      rw [nth_wl hj]
      exact (poly_equality (idx_lt hj) ha).mpr (idx_ne a j)
  have tnE : T (Code.neg (E b a t)) := by
    rw [cl.neg _ sEa, E, cl.atom _ _ (closed_A b a ht) (closed_R b ht), poly_equality ha ha]
    exact fun h => h rfl
  have sθ := sent_theta hσ ht a
  have tθ := snd _ sθ (theta_proof (Γ := (0 : V)) hσ ht ha)
  unfold theta at tθ sθ
  have sg : Sent (Code.and (Bsel b t a) (Code.neg (E b a t))) := sentAnd _ _ sB (sentNeg _ sEa)
  rw [cl.impl sg (sentIff _ _ (sent_Csel hσ ht) (sentEntry hσ a)), cl.and _ _ sB (sentNeg _ sEa),
    cl.bicond (sent_Csel hσ ht) (sentEntry hσ a)] at tθ
  exact tθ ⟨tB, tnE⟩

/-- Display (poly-outer): the exact truth condition of the polynomial outer
disjunction, for every internal sentence list. -/
theorem od_poly (cl : TermClausesNV T) (snd : SndH T) (aeq : AEq T) (σ : V) (hσ : SentSeq σ) :
    T (Dsel σ) ↔ ∃ i < len σ, T (nth σ i) := by
  rw [Dsel_eq]
  split
  · rename_i h
    simp [h, cl.neg _ sentZeroEq, cl.atomTrue]
  rw [cl.existential (body_only hσ) (freeIn_polyBody hσ) (fun t ht => sent_body_inst hσ ht)]
  simp only [sub_body hσ]
  constructor
  · rintro ⟨t, ht, h⟩
    rw [cl.and _ _ (sent_bound ht _) (sent_Csel hσ ht), cl.bound_correct ht] at h
    exact ⟨value t, h.1, (selection_truth cl.toAtomBool snd aeq hσ ht h.1).mp h.2⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨num i, num_closed i, ?_⟩
    rw [cl.and _ _ (sent_bound (num_closed i) _) (sent_Csel hσ (num_closed i)),
      cl.bound_correct (num_closed i),
      selection_truth cl.toAtomBool snd aeq hσ (num_closed i) (by simpa using hi)]
    simpa using ⟨hi, h⟩

/-! ### Bounded induction through the polynomial apparatus -/

/-- The polynomial outer disjunction, with `0=0` and `0≠0` as the true and false
sentences. -/
def polyApparatus : Apparatus := ⟨DselP, .eqn .zero .zero, .neg (.eqn .zero .zero)⟩

theorem polyApparatus_legal : polyApparatus.Legal V where
  d s hs := sent_Dsel hs
  tt _ := by simpa [polyApparatus, zeroEq] using sentZeroEq (V := V)
  ff _ := by simpa [polyApparatus, zeroEq] using sentNeg _ (sentZeroEq (V := V))

theorem polyApparatus_good (cl : TermClausesNV T) (snd : SndH T) (aeq : AEq T) :
    polyApparatus.Good T where
  boolean := ⟨cl.neg, cl.and⟩
  od s hs := od_poly cl snd aeq s hs
  tt _ := by simpa [polyApparatus, zeroEq] using cl.atomTrue
  ff _ := by
    simpa [polyApparatus, zeroEq] using
      (cl.neg _ sentZeroEq).not.mpr (Classical.not_not.mpr cl.atomTrue)

/-- `CT⁻_term + Snd + A_=` gives `IΔ₀(T)` for the original predicate. -/
theorem inductionRaw_of_AEq (cl : TermClausesNV T) (snd : SndH T) (aeq : AEq T)
    (typ : ∀ e, T e → Sent e) (φ : BFormula (k+1)) (params : V)
    (initial : φ.holdsRaw T (adjoin 0 params))
    (step : ∀ i : V, φ.holdsRaw T (adjoin i params) → φ.holdsRaw T (adjoin (i+1) params)) :
    ∀ i : V, φ.holdsRaw T (adjoin i params) :=
  Apparatus.boundedInductionRaw polyApparatus_legal (polyApparatus_good cl snd aeq) typ φ params
    initial step

/-! ### The converse: `A_=` from bounded truth induction -/

/-- Truth of all entries of an internal list from the Θ-instances of bounded
induction (round-2 β-table reading), given that each entry is true when all
earlier entries are. -/
theorem listTrue_of_thetaInduction {P : V → Prop} (ind : ThetaInduction P) (ℓ : V)
    (step : ∀ k < len ℓ, (∀ j < k, P (nth ℓ j)) → P (nth ℓ k)) : ∀ k < len ℓ, P (nth ℓ k) := by
  let m := len ℓ
  let B := ℓ
  have bound : ∀ i < len ℓ, nth ℓ i ≤ B := fun i _ => nth_le ℓ i
  obtain ⟨c, d, table⟩ := beta_table ℓ B bound
  have all : ∀ k, thetaB.holdsRaw P (adjoin k (thetaParams c d m B)) := by
    apply ind c d m B
    · rw [thetaB_holds]; intro i hi; simp at hi
    · intro k hk
      rw [thetaB_holds] at hk ⊢
      intro i hi im e _ he
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
      · exact hk i lt im e (lt_succ_iff_le.mpr ((entry_unique he (table i im)) ▸ bound i im)) he
      · rw [entry_unique he (table i im)]
        exact step i im (fun j hj => hk j hj (lt_trans hj im) _
          (lt_succ_iff_le.mpr (bound j (lt_trans hj im))) (table j (lt_trans hj im)))
  intro k hk
  exact (thetaB_holds P c d m B (k+1)).mp (all (k+1)) k (by simp) hk (nth ℓ k)
    (lt_succ_iff_le.mpr (bound k hk)) (table k hk)

/-- The prefix conjunctions `ℓ_0 = (0=0)`, `ℓ_{j+1} = (s₀=r) ∧ … ∧ (s_j=r)`;
parameter `⟪s, r⟫`. -/
def prefixListP : Program :=
  .condEq Program.k .zero (.eqn .zero .zero) (.call lpreP (.pair (.minus Program.k .one) Program.par))

noncomputable def prefixList (s r : V) : V := Program.tab prefixListP (len s + 1) ⟪s, r⟫

theorem len_prefixList (s r : V) : len (prefixList s r) = len s + 1 := Program.len_tab ..

theorem nth_prefixList_zero (s r : V) : nth (prefixList s r) 0 = zeroEq := by
  rw [prefixList, Program.tab_entry _ _ _ _ (by simp)]; simp [prefixListP, Program.k, zeroEq]

theorem nth_prefixList_succ {s r j : V} (hj : j < len s) :
    nth (prefixList s r) (j+1) = lpre s r j := by
  rw [prefixList, Program.tab_entry _ _ _ _ (by simpa using hj)]
  simp [prefixListP, Program.k, Program.par, lpre]

/-- The converse of §4: the value and Boolean clauses and the Θ-instances of
`IΔ₀(T)` give `A_=`. The prefix conjunctions are read through a β-table and their
truth is proved by bounded truth induction (display (poly-prefix-induction)). -/
theorem AEq_of_thetaInduction (cl : AtomBool T) (ind : ThetaInduction T) : AEq T := by
  intro s r hm hs hr hv
  have all := listTrue_of_thetaInduction ind (prefixList s r) (by
    intro k hk prev
    rw [len_prefixList] at hk
    rcases zero_or_succ k with rfl | ⟨j, rfl⟩
    · rw [nth_prefixList_zero]; exact cl.atomTrue
    · have hj : j < len s := by simpa using hk
      rw [nth_prefixList_succ hj]
      rcases zero_or_succ j with rfl | ⟨i, rfl⟩
      · rw [lpre_zero]; exact (cl.atom _ _ (hs 0 hj) hr).mpr (hv 0 hj)
      · have hi : i < len s := lt_trans (by simp) hj
        have tprev : T (lpre s r i) := by
          have := prev (i+1) (by simp)
          rwa [nth_prefixList_succ hi] at this
        rw [lpre_succ, cl.and _ _ (sent_lpre hs hr hi) (sent_eqEntry hs hr hj)]
        exact ⟨tprev, (cl.atom _ _ (hs _ hj) hr).mpr (hv _ hj)⟩)
  obtain ⟨j, hj⟩ : ∃ j, len s = j + 1 := by
    rcases zero_or_succ (len s) with e | ⟨j, e⟩
    · exact absurd e (pos_iff_ne_zero.mp hm)
    · exact ⟨j, e⟩
  have last := all (j+1) (by rw [len_prefixList, hj]; simp)
  rw [nth_prefixList_succ (by rw [hj]; simp)] at last
  rw [Lc_eq, if_neg (pos_iff_ne_zero.mp hm), hj]
  simpa using last

end Poly
end PropSnd.Hilbert
