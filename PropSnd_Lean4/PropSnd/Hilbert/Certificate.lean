import PropSnd.Hilbert.Rules

/-!
# Round 2 (G1): the selection certificate for the Hilbert calculus

These are the proofs of `PropSnd/Arithmetic/Certificate.lean`, now for the Hilbert
calculus: `Pr` becomes `HPr Γ` and `Rules.*` becomes `HRules.*`. The selector
constructions `G`, `Edge`, `Mx`, `Row`, `E`, `Θ` are the original ones. The
recursions on `n` are PA induction for arithmetic predicates (`paInd`); the
provability predicate `HPr` is arithmetically definable (`hprDefinable`).

`modelCertificateH` is the model-level form of the core proof's display (1):
every internal sentence list `s` and every `a < lh(s)` have an internal Hilbert
proof of `θ(s,a)` from no premises. `paCertificateH` is the corresponding
theorem of PA. As in round 1 (gap G7), this is a PA-provable *existence*
statement, not a primitive recursive proof generator `P`.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
variable {Γ : V}

/-- Internal projection from a left fold with no padding. -/
theorem guardProjectionH (b a i j n : V) (hj : j < n) :
    HPr Γ (imp (G b (num a) i n) (Edge b (num a) i j)) := by
  induction n using paInd
  · unfold G; arith_def
  case z => simp at hj
  case step n ih =>
    rw [G_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with lt | rfl
    · rw [if_neg (ne_of_gt (lt_of_le_of_lt (zero_le _) lt))]
      exact HRules.trans _ _ _ (HRules.projLeft _ _) (ih lt)
    · by_cases e : j = 0
      · rw [if_pos e]; exact HRules.identity _
      · rw [if_neg e]; exact HRules.projRight _ _

theorem diagonalProofH (b a n : V) : HPr Γ (G b (num a) a n) := by
  induction n using paInd
  · unfold G; arith_def
  case z => rw [G_zero]; exact HRules.identity zeroEq
  case step n ih =>
    have edge : HPr Γ (Edge b (num a) a n) := by rw [edge_num]; exact HRules.reflexive _
    rw [G_succ]
    by_cases h : n = 0
    · rw [if_pos h]; exact edge
    · rw [if_neg h]; exact HRules.conjoin _ _ ih edge

/-- The chain of projected edges connects `Z_p` with `Z_q` in every wrong row. -/
theorem wrongEndpointH {b a i : V} (ha : a < b) (hi : i < b) (hne : a ≠ i) :
    HPr Γ (imp (Code.and (E b) (G b (num a) i (H b))) (z b (b+factorial b))) := by
  let g := G b (num a) i (H b)
  let ctx := Code.and (E b) g
  have sg : Sent g := sentG _ _ _ _
  have sc : Sent ctx := sentAnd _ _ (sentE _) sg
  let m := min a i
  let d := max a i - m
  have mm : m ≤ max a i := (min_le_left _ _).trans (le_max_left _ _)
  have mx : max a i < b := max_lt ha hi
  have md : m < max a i := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [m, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [m, min_eq_right h.le, max_eq_left h.le] using h
  have pos : 0 < d := tsub_pos_of_lt md
  obtain ⟨t, ht⟩ := factorial_multiple b d pos ((tsub_le_self : d ≤ max a i).trans mx.le)
  have start : HPr Γ (imp ctx (z b b)) :=
    HRules.start (E b) g _ (HRules.projLeft _ _)
  haveI : Language.DefinablePred ℒₒᵣ (fun y : V => HPr Γ (imp ctx (z b y))) := by arith_def
  rw [ht]
  apply walk (P := fun y => HPr Γ (imp ctx (z b y))) b d t start
  intro j hj ih
  let v := b+d*j
  let s := v-m
  have mv : m ≤ v := (mm.trans mx.le).trans le_self_add
  have ev : s+m = v := tsub_add_cancel_of_le mv
  have ev' : s+max a i = v+d := by
    calc
      _ = s+(m+d) := congrArg (s+·) (add_tsub_cancel_of_le mm).symm
      _ = v+d := by rw [←add_assoc,ev]
  have vq : v < b+factorial b := by
    rw [ht]; exact add_lt_add_left (mul_lt_mul_of_pos_left hj pos) _
  have sh : s < H b := lt_trans (lt_of_le_of_lt tsub_le_self vq) (by simp [H])
  have edge := HRules.trans (Γ := Γ) ctx g (Edge b (num a) i s) (HRules.projRight _ _)
    (guardProjectionH b a i s _ sh)
  rw [edge_num] at edge
  rw [mul_add, mul_one, ←add_assoc]
  change HPr Γ (imp ctx (z b (v+d)))
  by_cases al : a ≤ i
  · have l : s+a=v := by simpa [m,min_eq_left al] using ev
    have r : s+i=v+d := by simpa [max_eq_right al] using ev'
    rw [l,r] at edge
    exact HRules.edgeFwd ctx _ _ ih edge
  · have il := le_of_not_ge al
    have l : s+i=v := by simpa [m,min_eq_right il] using ev
    have r : s+a=v+d := by simpa [max_eq_left il] using ev'
    rw [l,r] at edge
    exact HRules.edgeBack ctx _ _ ih edge

theorem branchH {s a i : V} (hs : SentSeq s) (ha : a < len s) (hi : i < len s) :
    HPr Γ (imp (Code.and (E (len s)) (Row s (num a) i)) (nth s a)) := by
  by_cases e : a=i
  · subst i
    exact HRules.rowGood _ _ _
  · let g := G (len s) (num a) i (H (len s))
    have sg : Sent g := sentG _ _ _ _
    have hn : HPr Γ (imp (E (len s)) (Code.neg (z (len s) (len s+factorial (len s))))) :=
      HRules.projRight _ _
    have bad := HRules.impossible (E (len s)) g _ (nth s a) (wrongEndpointH ha hi e) hn
    exact HRules.rowBad _ g _ _ bad

theorem forwardH {s a : V} (hs : SentSeq s) (ha : a < len s) (n : V)
    (hn : 0 < n) (hb : n ≤ len s) :
    HPr Γ (imp (Code.and (E (len s)) (Mx s (num a) n)) (nth s a)) := by
  induction n using paInd
  · arith_def
  case z => simp at hn
  case step n ih =>
    have lt : n < len s := succ_le_iff_lt.mp hb
    have q := branchH (Γ := Γ) hs ha lt
    rw [Mx_succ]
    by_cases e : n=0
    · rw [if_pos e]; exact q
    · rw [if_neg e]
      exact HRules.orCases _ _ _ _ (ih (pos_iff_ne_zero.mpr e) lt.le) q

theorem injectH {s a : V} (hs : SentSeq s) (n : V) (ha : a<n) :
    HPr Γ (imp (Row s (num a) a) (Mx s (num a) n)) := by
  induction n using paInd
  · arith_def
  case z => simp at ha
  case step n ih =>
    rw [Mx_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ha) with lt | rfl
    · rw [if_neg (ne_of_gt (lt_of_le_of_lt (zero_le _) lt))]
      exact HRules.trans _ _ _ (ih lt) (HRules.injLeft _ _)
    · by_cases e : a=0
      · rw [if_pos e]; exact HRules.identity _
      · rw [if_neg e]; exact HRules.injRight _ _

/-- Display (1) of the core proof, for the Hilbert calculus, in every model of PA:
`θ(s,a) = (Z_p ∧ ¬Z_q) → (C_s(ā) ↔ φ_a)` has an internal Hilbert proof. -/
theorem modelCertificateH (s a : V) (hs : SentSeq s) (ha : a < len s) :
    HPr Γ (Θ s a) := by
  rw [theta_eq _ _ hs]
  refine HRules.finish _ _ _ ?_ ?_
  · exact forwardH hs ha _ (lt_of_le_of_lt (zero_le _) ha) le_rfl
  · exact HRules.trans _ (Row s (num a) a) _
      (HRules.attach _ _ (diagonalProofH (len s) a (H (len s)))) (injectH hs _ ha)

/-- The PA sentence: for every sentence list `s` and `a < lh(s)` there is an
internal Hilbert proof of `θ(s,a)` from the empty premise list. -/
def certificateSentenceH : Sentence ℒₒᵣ :=
  “∀ s a, !sentenceSeqDef s → ∀ n, !lenDef n s → a < n →
    ∃ f p, !(binaryApp thetaProg) f s a ∧ !hproofDef 0 p f”

theorem paCertificateH : 𝗣𝗔 ⊢ certificateSentenceH := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simp [certificateSentenceH, models_iff]
  intro s a hs ha
  exact modelCertificateH (V := M) (Γ := 0) s a hs ha

end PropSnd.Hilbert
