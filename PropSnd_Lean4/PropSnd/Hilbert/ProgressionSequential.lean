import PropSnd.Hilbert.ProgressionForward

namespace PropSnd.Hilbert.Progression
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- A fixed internal parameter for a uniformly arithmetic outer constructor. -/
private def rowStep (D : Program) : Program :=
  .neg (.disj (.entry (.snd Program.par) Program.k)
    (.call D (.pair (.fst Program.par) Program.acc)))

private noncomputable def negPrefix (D : Program) (p s j : V) : V :=
  Program.tab (rowStep D) j ⟪p,s⟫

private noncomputable def auxRow (D : Program) (p s j : V) : V :=
  Code.or (nth s j) (D.eval ⟪p,negPrefix D p s j⟫)

private theorem negPrefix_succ (D : Program) (p s j : V) :
    negPrefix D p s (j+1) = concat (negPrefix D p s j) (Code.neg (auxRow D p s j)) := by
  simp [negPrefix, Program.tab_succ, rowStep, auxRow, Program.par, Program.k, Program.acc]

private theorem negPrefix_entry (D : Program) (p s j h : V) (lt : h < j) :
    nth (negPrefix D p s j) h = Code.neg (auxRow D p s h) := by
  rw [negPrefix, Program.tab_entry _ _ _ _ lt]
  simp [rowStep, auxRow, negPrefix, Program.par, Program.k, Program.acc]

private theorem len_negPrefix (D : Program) (p s j : V) : len (negPrefix D p s j) = j :=
  Program.len_tab _ _ _

private theorem negPrefix_closed {D : Program} {p b : V}
    (legal : ∀ σ, SentSeq σ → len σ ≤ b → Sent (D.eval ⟪p,σ⟫))
    {s : V} (hs : SentSeq s) (j : V) : j ≤ b → SentSeq (negPrefix D p s j) := by
  induction j using paInd
  · unfold negPrefix; arith_def
  case z => simp [negPrefix, SentSeq]
  case step j ih =>
    intro hj i hi
    have hj' : j ≤ b := ((lt_succ_iff_le.mpr le_rfl).trans_le hj).le
    have le : i ≤ j := lt_succ_iff_le.mp (by simpa [len_negPrefix] using hi)
    rcases lt_or_eq_of_le le with h | rfl
    · rw [negPrefix_succ, concat_nth_lt _ _ (by simpa [len_negPrefix] using h)]
      exact ih hj' i (by simpa [len_negPrefix] using h)
    · rw [negPrefix_succ, concat_nth_len' _ _ (len_negPrefix D p s i)]
      exact sentNeg _ (sentOr _ _ (sentEntry hs _) (legal _ (ih hj') (by simpa [len_negPrefix] using hj')))

theorem sequentialInduction_bounded {T : V → Prop} (D : Program) (p b : V)
    (bc : BooleanClauses T)
    (legal : ∀ σ, SentSeq σ → len σ ≤ b → Sent (D.eval ⟪p,σ⟫))
    (accurate : ∀ σ, SentSeq σ → len σ ≤ b →
      (T (D.eval ⟪p,σ⟫) ↔ ∃ i < len σ, T (nth σ i)))
    (s : V) (hs : SentSeq s) (hsb : len s ≤ b)
    (initial : T (nth s 0))
    (step : ∀ i, i+1 < len s → T (nth s i) → T (nth s (i+1))) :
    ∀ j < len s, T (nth s j) := by
  intro j hj
  have positive := lt_of_le_of_lt (zero_le j) hj
  let I := {i : V // i < len s}
  let g : PropSnd.Outer.Segment I := {
    origin := ⟨0,positive⟩
    before := fun i j => i.val < j.val
    consecutive := fun i j => j.val = i.val+1
    firstOrPred := by
      intro i
      rcases zero_or_succ i.val with eq | ⟨k,eq⟩
      · exact Or.inl (Subtype.ext eq)
      · exact Or.inr ⟨⟨k,lt_trans (by simp : k<k+1) (eq ▸ i.property)⟩,eq⟩
    beforeOfNext := by intro i j e; simp [e]
    transBefore := fun hi hj => lt_trans hi hj }
  have rowSent (i : I) : Sent (auxRow D p s i) :=
    sentOr _ _ (sentEntry hs _) (legal _ (negPrefix_closed legal hs _ (i.property.le.trans hsb)) (by simpa [len_negPrefix] using i.property.le.trans hsb))
  apply PropSnd.Outer.sequentialOfTruthRecursion g (fun i => T (nth s i.val))
    (fun i => T (auxRow D p s i.val)) ?_ initial ?_ ⟨j,hj⟩
  · intro i
    change T (Code.or (nth s i.val) (D.eval ⟪p,negPrefix D p s i.val⟫)) ↔
      T (nth s i.val) ∨ ∃ h : I, h.val < i.val ∧ ¬T (auxRow D p s h.val)
    rw [bc.disj (sentEntry hs _) (legal _ (negPrefix_closed legal hs _ (i.property.le.trans hsb)) (by simpa [len_negPrefix] using i.property.le.trans hsb)),
      accurate _ (negPrefix_closed legal hs _ (i.property.le.trans hsb)) (by simpa [len_negPrefix] using i.property.le.trans hsb)]
    apply or_congr_right
    constructor
    · rintro ⟨h,lt,good⟩
      have hi : h < i.val := by simpa [len_negPrefix] using lt
      rw [negPrefix_entry _ _ _ _ _ hi] at good
      exact ⟨⟨h,hi.trans i.property⟩,hi, (bc.neg _ (rowSent ⟨h, hi.trans i.property⟩)).mp good⟩
    · rintro ⟨h,lt,bad⟩
      have hi : h.val < i.val := lt
      refine ⟨h.val,by simpa [len_negPrefix] using hi,?_⟩
      rw [negPrefix_entry _ _ _ _ _ hi]
      exact (bc.neg _ (rowSent _)).mpr bad
  · intro i k eq good
    change k.val=i.val+1 at eq
    rw [eq]; exact step _ (eq ▸ k.property) good

/-- Empty-premise implication projecting an arbitrary prior line. -/
theorem fold_projection {s Γ : V} (hs : SentSeq s) (n : V) :
    n ≤ len s → ∀ i < n, HPr Γ (imp (fold s n) (nth s i)) := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    intro hn i hi
    have h : n < len s := (lt_succ_iff_le.mpr le_rfl).trans_le hn
    rw [fold_succ]
    by_cases hz : n=0
    · have hi0 : i=0 := by simpa [hz] using hi
      rw [if_pos hz, hz, hi0]
      exact HRules.identity _ (hs 0 (hz ▸ h))
    · rw [if_neg hz]
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
      · exact HRules.trans _ _ _ (HRules.projLeft _ _ (fold_sent hs _ h.le) (hs n h))
          (ih h.le i hi) (sentAnd _ _ (fold_sent hs _ h.le) (hs n h))
          (fold_sent hs _ h.le) (hs i (hi.trans h))
      · exact HRules.projRight _ _ (fold_sent hs _ h.le) (hs _ h)

theorem fold_truth_projects {T : V → Prop} (bc : BooleanClauses T) (ps : SndH T) {s : V}
    (hs : SentSeq s) (n : V) (hn : n ≤ len s) (ht : T (fold s n)) {i : V} (hi : i < n) :
    T (nth s i) := by
  have ss := fold_sent hs n hn
  have st := hs i (hi.trans_le hn)
  exact (bc.impl ss st).mp (ps _ (sentImp _ _ ss st) (fold_projection hs n hn i hi)) ht

open private foldP from PropSnd.Hilbert.ProgressionForward

private noncomputable def prefixList (p : V) : V :=
  Program.tab (.call foldP (.pair (.plus Program.k .one) Program.par)) (len p) p

@[simp] private theorem prefixList_len (p : V) : len (prefixList p) = len p := Program.len_tab ..

private theorem prefixList_nth (p j : V) (hj : j < len p) :
    nth (prefixList p) j = fold p (j+1) := by
  unfold prefixList
  rw [Program.tab_entry _ _ _ _ hj]
  simp [fold, Program.k, Program.par]

/-- Local outer correctness below a bound greater than the length of the
particular proof suffices for the conclusion of that proof. -/
theorem proof_sound_bounded {T : V → Prop} (D : Program) (param b : V)
    (bc : BooleanClauses T) (ps : SndH T)
    (legal : ∀ σ, SentSeq σ → len σ ≤ b → Sent (D.eval ⟪param,σ⟫))
    (accurate : ∀ σ, SentSeq σ → len σ ≤ b →
      (T (D.eval ⟪param,σ⟫) ↔ ∃ i < len σ, T (nth σ i)))
    {Γ p f : V} (hp : HProof Γ p f) (hbound : len p ≤ b)
    (prem : ∀ j < len Γ, T (nth Γ j)) : T f := by
  have hs : SentSeq p := fun j hj => (hp.1 j hj).1
  obtain ⟨n, hlen, hlast⟩ := hp.2
  have hn : n < len p := by rw [hlen]; simp
  have line (i : V) (hi : i < len p) (old : ∀ j < i, T (nth p j)) : T (nth p i) := by
    obtain ⟨sent, just⟩ := hp.1 i hi
    rcases just with ax | ⟨j, hj, eq⟩ | ⟨j, hj, l, hl, eq⟩
    · exact axiom_true bc ax sent
    · exact eq ▸ prem j hj
    · have sl := (hp.1 l (hl.trans hi)).1
      rw [eq] at sl
      have tl := old l hl
      rw [eq] at tl
      exact (bc.impl ((sent_imp_iff _ _).mp sl).1 sent).mp tl (old j hj)
  have hinit : T (nth (prefixList p) 0) := by
    have h0 : 0 < len p := (zero_le n).trans_lt hn
    rw [prefixList_nth _ _ h0, fold_succ, if_pos rfl]
    exact line 0 h0 (by intro i hi; simp at hi)
  have hseq : SentSeq (prefixList p) := by
    intro j hj
    rw [prefixList_len] at hj
    rw [prefixList_nth _ _ hj]
    exact fold_sent hs _ (succ_le_iff_lt.mpr hj)
  have hstep (j : V) (hj : j+1 < len (prefixList p)) (hgood : T (nth (prefixList p) j)) :
      T (nth (prefixList p) (j+1)) := by
    rw [prefixList_len] at hj
    have hj' : j < len p := (lt_succ_iff_le.mpr le_rfl).trans hj
    rw [prefixList_nth _ _ hj'] at hgood
    rw [prefixList_nth _ _ hj, fold_succ, if_neg (ne_of_gt (lt_succ_iff_le.mpr (zero_le j)))]
    have hs' := fold_sent hs (j+1) hj.le
    exact (bc.and _ _ hs' (hs _ hj)).mpr ⟨hgood,
      line (j+1) hj (fun i hi => fold_truth_projects bc ps hs _ hj.le hgood hi)⟩
  have H := sequentialInduction_bounded D param b bc legal accurate (prefixList p)
    hseq (by simpa using hbound) hinit hstep n (by simpa using hn)
  rw [prefixList_nth _ _ hn] at H
  exact hlast ▸ fold_truth_projects bc ps hs _ (by rw [hlen]) H (lt_succ_iff_le.mpr le_rfl)

end PropSnd.Hilbert.Progression
