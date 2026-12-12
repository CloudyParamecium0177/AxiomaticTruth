import PropSnd.Hilbert.ProgressionMatrix

namespace PropSnd.Hilbert.Progression
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Witness
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def anchors (h k d : V) : V :=
  Code.and (markerAt h k d d) (Code.neg (markerAt h k d (d+factorial d)))

theorem anchors_closed (h k d : V) : Sent (anchors h k d) := by
  exact sentAnd _ _ (Standard.sent_eqn (num_closed _) (num_closed _))
    (sentNeg _ (Standard.sent_eqn (num_closed _) (num_closed _)))

theorem anchors_true {T : V → Prop} (cl : AtomBool T) (h k d : V) (hk : 0 < k) :
    T (anchors h k d) := by
  have s₁ := Standard.sent_eqn (num_closed (h+k*d)) (num_closed (h+k*d))
  have s₂ := Standard.sent_eqn (num_closed (h+k*(d+factorial d))) (num_closed (h+k*d))
  unfold anchors markerAt
  rw [cl.and _ _ s₁ (sentNeg _ s₂), cl.atom _ _ (num_closed _) (num_closed _), cl.neg _ s₂,
    cl.atom _ _ (num_closed _) (num_closed _)]
  simp only [val_num, true_and]
  exact (ne_of_gt (add_lt_add_left (mul_lt_mul_of_pos_left
    (lt_add_of_pos_right d (factorial_pos d)) hk) h))

private noncomputable def branch (h k d s t i : V) :=
  Code.and (rowCode h k d i (H d) t) (nth s i)

private theorem branch_closed {s t : V} (hs : SentSeq s) (ht : ClosedTerm t)
    (h k d i : V) : Sent (branch h k d s t i) :=
  sentAnd _ _ (row_closed _ _ _ _ _ ht) (sentEntry hs _)

private theorem matrix_step {s : V} (hs : SentSeq s) (h k d n t : V) :
    replace 0 t (matrix h k d s (n+1)) = if n=0 then branch h k d s t n
      else Code.or (replace 0 t (matrix h k d s n)) (branch h k d s t n) :=
  matrix_inst_succ hs h k d n t

theorem matrix_inject {s t : V} (hs : SentSeq s) (ht : ClosedTerm t) (h k d a n : V) :
    a < n → HPr (0 : V) (imp (branch h k d s t a) (replace 0 t (matrix h k d s n))) := by
  induction n using paInd
  · unfold matrix; arith_def
  case z => simp
  case step n ih =>
    intro ha
    rw [matrix_step hs]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ha) with hl | rfl
    · rw [if_neg (ne_of_gt ((zero_le _).trans_lt hl))]
      have h₀ := matrix_closed hs ht h k d n
      have h₁ := branch_closed hs ht h k d n
      exact HRules.trans _ _ _ (ih hl) (HRules.injLeft _ _ h₀ h₁)
        (branch_closed hs ht h k d a) h₀ (sentOr _ _ h₀ h₁)
    · by_cases hz : a=0
      · rw [if_pos hz]
        exact HRules.identity _ (branch_closed hs ht h k d a)
      · rw [if_neg hz]
        exact HRules.injRight _ _ (matrix_closed hs ht h k d a) (branch_closed hs ht h k d a)

theorem matrix_forward {s t ctx out : V} (hs : SentSeq s) (ht : ClosedTerm t)
    (sc : Sent ctx) (so : Sent out) (h k d n : V)
    (hp : ∀ i < len s, HPr (0 : V) (imp (Code.and ctx (branch h k d s t i)) out)) :
    0 < n → n ≤ len s →
      HPr (0 : V) (imp (Code.and ctx (replace 0 t (matrix h k d s n))) out) := by
  induction n using paInd
  · unfold matrix; arith_def
  case z => simp
  case step n ih =>
    intro _ hn
    rw [matrix_step hs]
    have hi : n < len s := succ_le_iff_lt.mp hn
    by_cases hz : n=0
    · rw [if_pos hz]; exact hp n hi
    · rw [if_neg hz]
      exact HRules.orCases _ _ _ _
        (ih (pos_iff_ne_zero.mpr hz) hi.le) (hp n hi) sc so
        (matrix_closed hs ht h k d n) (branch_closed hs ht h k d n)

/-- The exact remaining syntactic certificate for a wrong row. The matrix proof
uses this only with closed names and bounded distinct indices. -/
def WrongRowProof : Prop :=
  ∀ h k d a i t u : V, a < d → i < d → a ≠ i → ClosedTerm t → Sent u →
    HPr (0 : V) (imp (Code.and (Code.and (anchors h k d) (rowCode h k d a (H d) t))
      (rowCode h k d i (H d) t)) u)

theorem matrix_truth {T : V → Prop} (cl : AtomBool T) (ps : SndH T) (wrong : WrongRowProof (V := V))
    {h k d s t a : V} (hs : SentSeq s) (ht : ClosedTerm t) (hk : 0 < k)
    (ha : a < len s) (hb : len s ≤ d) (diagonal : T (rowCode h k d a (H d) t)) :
    T (replace 0 t (matrix h k d s (len s))) ↔ T (nth s a) := by
  let ctx := Code.and (anchors h k d) (rowCode h k d a (H d) t)
  have sa := anchors_closed h k d
  have sr := row_closed h k d a (H d) ht
  have sc : Sent ctx := sentAnd _ _ sa sr
  have ctxTrue : T ctx := (cl.and _ _ sa sr).mpr ⟨anchors_true cl h k d hk, diagonal⟩
  have sp := sentEntry hs a
  have sm := matrix_closed hs ht h k d (len s)
  constructor
  · intro hm
    have proof := matrix_forward hs ht sc sp h k d (len s) (fun i hi => by
      by_cases he : a=i
      · subst i
        exact HRules.rowGood _ _ _ sc sr sp
      · exact HRules.rowBad _ _ _ _ (wrong h k d a i t _ (ha.trans_le hb)
          (hi.trans_le hb) he ht sp) sc (row_closed _ _ _ _ _ ht) (sentEntry hs i) sp)
      ((zero_le a).trans_lt ha) le_rfl
    exact (cl.impl (sentAnd _ _ sc sm) sp).mp (ps _ (sentImp _ _ (sentAnd _ _ sc sm) sp) proof)
      ((cl.and _ _ sc sm).mpr ⟨ctxTrue,hm⟩)
  · intro hp
    have sb := branch_closed hs ht h k d a
    exact (cl.impl sb sm).mp (ps _ (sentImp _ _ sb sm) (matrix_inject hs ht h k d a _ ha))
      ((cl.and _ _ sr sp).mpr ⟨diagonal,hp⟩)

theorem outer_truth {T : V → Prop} (cl : TermClauses T) (ps : SndH T) (wrong : WrongRowProof (V := V))
    {h k d s : V} (hs : SentSeq s) (hk : 0 < k) (hb : len s ≤ d)
    (good : ∀ i < d, GoodAt T (h+k*i)) :
    T (outerP.eval ⟪⟪h,⟪k,d⟫⟫,s⟫) ↔ ∃ i < len s, T (nth s i) := by
  rw [outer_eval]
  by_cases hz : len s = 0
  · rw [if_pos hz]
    simp [hz, cl.neg _ sentZeroEq, cl.toAtomBool.atomTrue]
  · rw [if_neg hz]
    have legal : Only 0 (Code.and (progressGuard h k (len s)) (matrix h k d s (len s))) := by
      intro v r hv
      simp [progressGuard_onlyZero h k (len s) v r hv, matrix_only hs h k d (len s) v r hv]
    rw [WClauses.truth_exQ ((wclauses_term_iff T).mpr cl) witnessClass_term (sent_ex legal)]
    constructor
    · rintro ⟨t, ht, hh⟩
      rw [sub_and, cl.and _ _ (progressGuard_sent_inst h k (len s) ht) (matrix_closed hs ht h k d (len s))] at hh
      obtain ⟨i, hi, hv⟩ := (progressGuard_truth cl h k (len s) ht).mp hh.1
      exact ⟨i,hi,(matrix_truth cl.toAtomBool ps wrong hs ht hk hi hb
        (diagonal_true ps (good i (hi.trans_le hb)) ht hv)).mp hh.2⟩
    · rintro ⟨i,hi,htrue⟩
      let t := num (h+k*i)
      have ht := num_closed (h+k*i)
      have hv : value t = h+k*i := val_num _
      refine ⟨t, ht, ?_⟩
      rw [sub_and, cl.and _ _ (progressGuard_sent_inst h k (len s) ht) (matrix_closed hs ht h k d (len s))]
      exact ⟨(progressGuard_truth cl h k (len s) ht).mpr ⟨i,hi,hv⟩,
        (matrix_truth cl.toAtomBool ps wrong hs ht hk hi hb
          (diagonal_true ps (good i (hi.trans_le hb)) ht hv)).mpr htrue⟩

theorem propRef_of_progressionRegularity_of_wrong {T : V → Prop} (cl : TermClauses T) (ps : SndH T)
    (wrong : WrongRowProof (V := V)) (regular : ProgressionRegularity T) : PropRefH T := by
  intro Γ f _ prem _ ⟨p, hp⟩
  obtain ⟨h,k,hk,good⟩ := regular (len p+1) (by simp)
  exact proof_sound_bounded outerP ⟪h,⟪k,len p+1⟫⟫ (len p+1) ⟨cl.neg,cl.and⟩ ps
    (fun _ hs _ => outer_sent hs _ _ _) (fun _ hs hb => outer_truth cl ps wrong hs hk hb good)
    hp (le_of_lt (lt_succ_iff_le.mpr le_rfl)) prem

end PropSnd.Hilbert.Progression
