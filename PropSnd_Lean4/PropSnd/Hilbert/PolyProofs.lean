import PropSnd.Hilbert.PolySyntax

/-!
# Round 3: the uniform internal proofs of §4

All proofs are internal Hilbert proofs in the round-2 calculus, from an arbitrary
premise list `Γ` (in the applications, the empty list), for all internal lengths.
They are built by PA induction on arithmetic predicates, iterating the fixed
derived rules of `Hilbert.Derived`.

* `proj_Lc`: `L(s⃗, r) → (s_i = r)` for every `i < lh(s)` (restricted regularity);
* `repeat_Lc`: `E → L(ā,…,ā; ā)` with `E = (ā = ā)`, for the constant list of any
  length `m > 0`;
* `theta_proof`: display (poly-selection-proof),
  `(B_a(t) ∧ ¬E_a(t)) → (C_σ(t) ↔ φ_a)`, for every sentence list `σ`, closed term
  `t` and `a < lh(σ)`. For `b = 1` the antecedent is `(0=0) ∧ ¬E_0(t)` and no
  projection from `B_a` is used.
* `paThetaProof`: display (poly-proof-code) as a theorem of PA, in existence form
  (`PA ⊢ ∀σ t a (SentSeq(σ) ∧ ClTerm(t) ∧ a < lh(σ) → ∃p Proof_∅(p, θ(σ,t,a)))`).
  The paper's primitive recursive generator `p(σ,t,a)` is not constructed; only its
  existence is used.
-/

namespace PropSnd.Hilbert.Poly
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code Derived

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {Γ : V}

/-! ### Projections from `L(s⃗, r)` -/

section proj
variable {s r : V} (hs : ∀ i < len s, ClosedTerm (nth s i)) (hr : ClosedTerm r)
include hs hr

theorem sent_lpre {j : V} (hj : j < len s) : Sent (lpre s r j) := fun x u => sub_lpre x u hs hr j hj

theorem sent_eqEntry {j : V} (hj : j < len s) : Sent (Code.eqn (nth s j) r) := fun x u => by
  simp [hs j hj x u, hr x u]

theorem proj_lpre {i : V} (hi : i < len s) (d : V) :
    i + d < len s → HPr Γ (imp (lpre s r (i+d)) (Code.eqn (nth s i) r)) := by
  induction d using paInd
  · unfold lpre; arith_def
  case z =>
    intro _
    rcases zero_or_succ i with rfl | ⟨j, rfl⟩
    · simpa [lpre_zero] using HRules.identity (Γ := Γ) _ (sent_eqEntry hs hr hi)
    · simp only [add_zero, lpre_succ]
      exact HRules.projRight _ _ (sent_lpre hs hr (lt_trans (by simp) hi)) (sent_eqEntry hs hr hi)
  case step d ih =>
    intro h
    rw [← add_assoc] at h ⊢
    rw [lpre_succ]
    have lt : i + d < len s := lt_trans (by simp) h
    exact HRules.trans _ _ _ (HRules.projLeft _ _ (sent_lpre hs hr lt) (sent_eqEntry hs hr h))
      (ih lt) (sentAnd _ _ (sent_lpre hs hr lt) (sent_eqEntry hs hr h)) (sent_lpre hs hr lt)
      (sent_eqEntry hs hr hi)

/-- The projection `L(s⃗, r) → (s_i = r)`, for every entry of a list of any length. -/
theorem proj_Lc {i : V} (hi : i < len s) : HPr Γ (imp (Lc s r) (Code.eqn (nth s i) r)) := by
  have ne : len s ≠ 0 := pos_iff_ne_zero.mp (lt_of_le_of_lt (zero_le i) hi)
  rw [Lc_eq, if_neg ne]
  have le : i ≤ len s - 1 := le_tsub_of_add_le_right (succ_le_iff_lt.mpr hi)
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp le
  rw [hd]
  exact proj_lpre hs hr hi d (hd ▸ tsub_lt_self (pos_iff_ne_zero.mpr ne) one_pos)

end proj

/-! ### The repeated conjunction -/

/-- The constant list `(e, …, e)` of length `m`. -/
noncomputable def constList (m e : V) : V := Program.tab Program.par m e

theorem len_constList (m e : V) : len (constList m e) = m := Program.len_tab ..
theorem nth_constList {m e i : V} (hi : i < m) : nth (constList m e) i = e := by
  rw [constList, Program.tab_entry _ _ _ _ hi]; simp [Program.par]

theorem closed_constList (m a : V) : ∀ i < len (constList m (num a)), ClosedTerm (nth (constList m (num a)) i) := by
  intro i hi; rw [len_constList] at hi; rw [nth_constList hi]; exact num_closed a

theorem repeat_lpre (m a : V) (j : V) :
    j < m → HPr Γ (imp (Code.eqn (num a) (num a)) (lpre (constList m (num a)) (num a) j)) := by
  have sE : Sent (Code.eqn (num a) (num a) : V) := fun x u => by simp
  have cl := closed_constList m a
  have lenc := len_constList m (num a)
  induction j using paInd
  · unfold lpre; arith_def
  case z => intro h; rw [lpre_zero, nth_constList h]; exact HRules.identity _ sE
  case step j ih =>
    intro h
    have lt : j < m := lt_trans (by simp) h
    rw [lpre_succ, nth_constList h]
    exact Derived.pair (ih lt) (HRules.identity _ sE) sE
      (sent_lpre cl (num_closed a) (by rw [lenc]; exact lt)) sE

/-- `E → L(ā, …, ā; ā)` for the constant list of length `m > 0`. -/
theorem repeat_Lc {m : V} (hm : 0 < m) (a : V) :
    HPr Γ (imp (Code.eqn (num a) (num a)) (Lc (constList m (num a)) (num a))) := by
  rw [Lc_eq, len_constList, if_neg (pos_iff_ne_zero.mp hm)]
  exact repeat_lpre m a _ (tsub_lt_self hm one_pos)

/-! ### The selection proof -/

/-- The sentence code of display (poly-selection-proof):
`(B_a(t) ∧ ¬E_a(t)) → (C_σ(t) ↔ φ_a)`. -/
noncomputable def theta (σ t a : V) : V :=
  imp (Code.and (Bsel (len σ) t a) (Code.neg (E (len σ) a t))) (iffCode (Csel σ t) (nth σ a))

theorem sent_theta {σ t : V} (hσ : SentSeq σ) (ht : ClosedTerm t) (a : V) : Sent (theta σ t a) :=
  sentImp _ _ (sentAnd _ _ (sent_Bsel _ ht a) (sentNeg _ (sent_E _ _ ht)))
    (sentIff _ _ (sent_Csel hσ ht) (sentEntry hσ a))

/-- Display (poly-proof-code): for every sentence list `σ`, closed term `t` and
`a < lh(σ)`, the sentence `θ(σ, t, a)` has an internal Hilbert proof. -/
theorem theta_proof {σ t a : V} (hσ : SentSeq σ) (ht : ClosedTerm t) (ha : a < len σ) :
    HPr Γ (theta σ t a) := by
  set b := len σ with hb
  have sB := sent_Bsel b ht a
  have sE : ∀ i, Sent (E b i t) := fun i => sent_E b i ht
  have sg : Sent (Code.and (Bsel b t a) (Code.neg (E b a t))) := sentAnd _ _ sB (sentNeg _ (sE a))
  have sφ : ∀ i, Sent (nth σ i) := fun i => sentEntry hσ i
  have sβ : ∀ i, Sent (beta σ i t) := fun i => sent_beta hσ i ht
  have sc : ∀ j, Sent (cpre σ t j) := sent_cpre hσ ht
  -- (i) projections from `B_a(t)`
  have projB : ∀ i < b, i ≠ a → HPr Γ (imp (Bsel b t a) (E b i t)) := by
    intro i hi ne
    obtain ⟨j, hj, rfl⟩ := idx_surj ha hi ne
    have := proj_Lc (Γ := Γ) (closed_wl b ht a) (closed_R b ht) (i := j) (by rwa [len_wl])
    rwa [nth_wl hj] at this
  -- (ii) each branch implies `φ_a` under the guard
  have branch : ∀ i < b, HPr Γ (imp (Code.and (Code.and (Bsel b t a) (Code.neg (E b a t)))
      (beta σ i t)) (nth σ a)) := by
    intro i hi
    by_cases e : i = a
    · subst e
      exact HRules.rowGood _ _ _ sg (sentNeg _ (sE i)) (sφ i)
    · have h0 : HPr Γ (imp (Code.and (Bsel b t a) (Code.neg (E b a t))) (E b i t)) :=
        HRules.start _ _ _ (projB i hi e) sB (sentNeg _ (sE a)) (sE i)
      exact HRules.rowBad _ _ _ _ (exFalso _ h0 sg (sE i) (sφ a)) sg (sentNeg _ (sE i)) (sφ i) (sφ a)
  -- (iii) `(g ∧ C_j) → φ_a` along the prefixes
  have left : ∀ j : V, j < b → HPr Γ (imp (Code.and (Code.and (Bsel b t a) (Code.neg (E b a t)))
      (cpre σ t j)) (nth σ a)) := by
    intro j
    induction j using paInd
    · unfold cpre; arith_def
    case z => intro h; rw [cpre_zero]; exact branch 0 h
    case step j ih =>
      intro h
      rw [cpre_succ]
      exact HRules.orCases _ _ _ _ (ih (lt_trans (by simp) h)) (branch _ h) sg (sφ a) (sc j) (sβ _)
  -- (iv) `β_a → C_j` for `a ≤ j < b`, by disjunction introductions
  have right : ∀ d : V, a + d < b → HPr Γ (imp (beta σ a t) (cpre σ t (a + d))) := by
    intro d
    induction d using paInd
    · unfold cpre; arith_def
    case z =>
      intro _
      rcases zero_or_succ a with e | ⟨j, e⟩
      · rw [add_zero, e, cpre_zero]; exact HRules.identity _ (sβ 0)
      · rw [add_zero, e, cpre_succ]; exact HRules.injRight _ _ (sc j) (sβ _)
    case step d ih =>
      intro h
      rw [← add_assoc, cpre_succ]
      exact HRules.trans _ _ _ (ih (lt_trans (by simp) h)) (HRules.injLeft _ _ (sc _) (sβ _))
        (sβ a) (sc _) (sentOr _ _ (sc _) (sβ _))
  have last : b - 1 < b := tsub_lt_self (lt_of_le_of_lt (zero_le a) ha) one_pos
  have le : a ≤ b - 1 := le_tsub_of_add_le_right (succ_le_iff_lt.mpr ha)
  obtain ⟨d, hd⟩ := le_iff_exists_add.mp le
  -- `(g ∧ φ_a) → β_a`
  have toBeta : HPr Γ (imp (Code.and (Code.and (Bsel b t a) (Code.neg (E b a t))) (nth σ a))
      (beta σ a t)) :=
    Derived.pair (HRules.trans _ _ _ (HRules.projLeft _ _ sg (sφ a)) (HRules.projRight _ _ sB (sentNeg _ (sE a)))
        (sentAnd _ _ sg (sφ a)) sg (sentNeg _ (sE a)))
      (HRules.projRight _ _ sg (sφ a)) (sentAnd _ _ sg (sφ a)) (sentNeg _ (sE a)) (sφ a)
  have toC : HPr Γ (imp (Code.and (Code.and (Bsel b t a) (Code.neg (E b a t))) (nth σ a))
      (Csel σ t)) := by
    unfold Csel; rw [← hb, hd]
    exact HRules.trans _ _ _ toBeta (right d (hd ▸ last)) (sentAnd _ _ sg (sφ a)) (sβ a) (sc _)
  unfold theta Csel
  rw [← hb]
  exact iffIntro (left _ last) (by simpa [Csel, hb] using toC) sg (sc _) (sφ a)

/-! ### The PA form of display (poly-proof-code) -/

/-- `⟪σ, ⟪t, a⟫⟫ ↦ θ(σ, t, a)`. -/
def thetaP : Program :=
  Program.imp
    (.conj (.call LcP (.pair (.call wlP (.pair (.length (.fst .arg)) (.snd .arg)))
        (RP (.length (.fst .arg)) (.fst (.snd .arg)))))
      (.neg (.eqn (AP (.length (.fst .arg)) (.snd (.snd .arg)) (.fst (.snd .arg)))
        (RP (.length (.fst .arg)) (.fst (.snd .arg))))))
    (Program.iffCode (.call CselP (.pair (.fst .arg) (.fst (.snd .arg)))) (.entry (.fst .arg) (.snd (.snd .arg))))

theorem eval_thetaP (σ t a : V) : thetaP.eval ⟪σ, ⟪t, a⟫⟫ = theta σ t a := by
  simp [thetaP, theta, Program.imp, Program.iffCode, Bsel, Lc, wl, E, CselP, Csel, cpre]
  rfl

open private closedTermDef from PropSnd.Arithmetic.Theory in
/-- The PA sentence of display (poly-proof-code), in existence form: for every
sentence list `σ`, closed term `t` and `a < lh(σ)` there is an internal Hilbert proof
of `θ(σ, t, a)` from the empty premise list. -/
def thetaProofSentence : Sentence ℒₒᵣ :=
  “∀ s t a, !sentenceSeqDef s → !closedTermDef t → ∀ n, !lenDef n s → a < n →
    ∃ f p, !(ternaryApp thetaP) f s t a ∧ !hproofDef 0 p f”

theorem paThetaProof : 𝗣𝗔 ⊢ thetaProofSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simp [thetaProofSentence, models_iff, eval_thetaP]
  intro s t a hs ht ha
  exact theta_proof (V := M) (Γ := 0) hs ht ha

end PropSnd.Hilbert.Poly
