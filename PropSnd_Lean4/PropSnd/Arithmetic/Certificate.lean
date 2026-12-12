import PropSnd.Arithmetic.Schemata

namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Internal projection from a left fold with no padding. -/
theorem guardProjection (b a i j n : V) (hj : j < n) :
    Pr (imp (G b (num a) i n) (Edge b (num a) i j)) := by
  induction n using paInd
  · unfold G; arith_def
  case z => simp at hj
  case step n ih =>
    rw [G_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with lt | rfl
    · rw [if_neg (ne_of_gt (lt_of_le_of_lt (zero_le _) lt))]
      exact Rules.trans _ _ _ (Rules.projLeft _ _) (ih lt)
    · by_cases e : j = 0
      · rw [if_pos e]; exact Rules.identity _
      · rw [if_neg e]; exact Rules.projRight _ _

theorem diagonalProof (b a n : V) : Pr (G b (num a) a n) := by
  induction n using paInd
  · unfold G; arith_def
  case z => rw [G_zero]; exact Rules.identity zeroEq
  case step n ih =>
    have edge : Pr (Edge b (num a) a n) := by rw [edge_num]; exact Rules.reflexive _
    rw [G_succ]
    by_cases h : n = 0
    · rw [if_pos h]; exact edge
    · rw [if_neg h]; exact Rules.conjoin _ _ ih edge

/-- Every iterate asserts the existence of a proof vector. P in walk
is definable using proofDef and the arithmetic sentence constructor z. -/
theorem wrongEndpoint {b a i : V} (ha : a < b) (hi : i < b) (hne : a ≠ i) :
    Pr (imp (Code.and (E b) (G b (num a) i (H b))) (z b (b+factorial b))) := by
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
  have start : Pr (imp ctx (z b b)) :=
    Rules.start (E b) g _ (Rules.projLeft _ _)
  haveI : Language.DefinablePred ℒₒᵣ (fun y : V => Pr (imp ctx (z b y))) := by arith_def
  rw [ht]
  apply walk (P := fun y => Pr (imp ctx (z b y))) b d t start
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
  have edge := Rules.trans ctx g (Edge b (num a) i s) (Rules.projRight _ _) (guardProjection b a i s _ sh)
  rw [edge_num] at edge
  rw [mul_add, mul_one, ←add_assoc]
  change Pr (imp ctx (z b (v+d)))
  by_cases al : a ≤ i
  · have l : s+a=v := by simpa [m,min_eq_left al] using ev
    have r : s+i=v+d := by simpa [max_eq_right al] using ev'
    rw [l,r] at edge
    exact Rules.edgeFwd ctx _ _ ih edge
  · have il := le_of_not_ge al
    have l : s+i=v := by simpa [m,min_eq_right il] using ev
    have r : s+a=v+d := by simpa [max_eq_left il] using ev'
    rw [l,r] at edge
    exact Rules.edgeBack ctx _ _ ih edge

private theorem branch {s a i : V} (hs : SentSeq s) (ha : a < len s) (hi : i < len s) :
    Pr (imp (Code.and (E (len s)) (Row s (num a) i)) (nth s a)) := by
  by_cases e : a=i
  · subst i
    exact Rules.rowGood _ _ _
  · let g := G (len s) (num a) i (H (len s))
    have sg : Sent g := sentG _ _ _ _
    have hn : Pr (imp (E (len s)) (Code.neg (z (len s) (len s+factorial (len s))))) :=
      Rules.projRight _ _
    have bad := Rules.impossible (E (len s)) g _ (nth s a) (wrongEndpoint ha hi e) hn
    exact Rules.rowBad _ g _ _ bad

private theorem forward {s a : V} (hs : SentSeq s) (ha : a < len s) (n : V)
    (hn : 0 < n) (hb : n ≤ len s) :
    Pr (imp (Code.and (E (len s)) (Mx s (num a) n)) (nth s a)) := by
  induction n using paInd
  · arith_def
  case z => simp at hn
  case step n ih =>
    have lt : n < len s := succ_le_iff_lt.mp hb
    have q := branch hs ha lt
    rw [Mx_succ]
    by_cases e : n=0
    · rw [if_pos e]; exact q
    · rw [if_neg e]
      exact Rules.orCases _ _ _ _ (ih (pos_iff_ne_zero.mpr e) lt.le) q

private theorem inject {s a : V} (hs : SentSeq s) (n : V) (ha : a<n) :
    Pr (imp (Row s (num a) a) (Mx s (num a) n)) := by
  induction n using paInd
  · arith_def
  case z => simp at ha
  case step n ih =>
    rw [Mx_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ha) with lt | rfl
    · rw [if_neg (ne_of_gt (lt_of_le_of_lt (zero_le _) lt))]
      exact Rules.trans _ _ _ (ih lt) (Rules.injLeft _ _)
    · by_cases e : a=0
      · rw [if_pos e]; exact Rules.identity _
      · rw [if_neg e]; exact Rules.injRight _ _

theorem modelCertificate (s a : V) (hs : SentSeq s) (ha : a < len s) :
    ∃ p, ProofProp p (Θ s a) := by
  rw [theta_eq _ _ hs]
  refine Rules.finish _ _ _ ?_ ?_
  · exact forward hs ha _ (lt_of_le_of_lt (zero_le _) ha) le_rfl
  · exact Rules.trans _ (Row s (num a) a) _
      (Rules.attach _ _ (diagonalProof (len s) a (H (len s)))) (inject hs _ ha)

theorem paCertificate : 𝗣𝗔 ⊢ certificateSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simp [certificateSentence, models_iff]
  exact fun s a hs ha => modelCertificate (V := M) s a hs ha

end PropSnd.Arithmetic
