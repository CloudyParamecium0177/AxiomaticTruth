import PropSnd.Witness.ContextRowSyntax

namespace PropSnd.Witness.ContextSelector
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open Code ContextIteration ProofCode
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {Γ : V}

private theorem edge_sent (C u t b i j : V) (hc : OnlyVariable 0 C)
    (hu : Code.ClosedTerm u) (ht : Code.ClosedTerm t) : Sent (contextEdge C u t b i j) := by
  unfold contextEdge
  have h0 := closed_iter 0 C t hc ht j
  have h1 := closed_iter 0 C u hc hu (j+i)
  have h2 := closed_iter 0 C u hc hu b
  have he : Sent (eqn (iter 0 C j t) (iter 0 C b u)) := by
    intro x r; simp [h0 x r, h2 x r]
  have he' : Sent (eqn (iter 0 C (j+i) u) (iter 0 C b u)) := by
    intro x r; simp [h1 x r, h2 x r]
  exact sentIff _ _ he he'

private theorem guard_sent (C u t b i n : V) (hc : OnlyVariable 0 C)
    (hu : Code.ClosedTerm u) (ht : Code.ClosedTerm t) : Sent (contextGuard C u t b i n) := by
  induction n using paInd
  · unfold contextGuard; arith_def
  case z => rw [guard_zero]; exact sentImp _ _ sentZeroEq sentZeroEq
  case step n ih =>
    rw [guard_succ]
    split
    · exact edge_sent C u t b i n hc hu ht
    · exact sentAnd _ _ ih (edge_sent C u t b i n hc hu ht)

private theorem project_guard (C u t b i j n : V) (hc : OnlyVariable 0 C)
    (hu : Code.ClosedTerm u) (ht : Code.ClosedTerm t) (hj : j < n) :
    HPr Γ (imp (contextGuard C u t b i n) (contextEdge C u t b i j)) := by
  induction n using paInd
  · unfold contextGuard contextEdge HPr; arith_def
  case z => simp at hj
  case step n ih =>
    have sg := guard_sent C u t b i n hc hu ht
    have se := edge_sent C u t b i n hc hu ht
    have sj := edge_sent C u t b i j hc hu ht
    rw [guard_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with lt | rfl
    · rw [if_neg (ne_of_gt ((zero_le _).trans_lt lt))]
      obtain ⟨p, hp⟩ := ih lt
      exact ⟨_, trans_ok _ _ _ (projLeft_ok _ _ sg se) hp (sentAnd _ _ sg se) sg sj⟩
    · by_cases hn : j=0
      · rw [if_pos hn]; exact ⟨_, identity_ok _ sj⟩
      · rw [if_neg hn]; exact ⟨_, projRight_ok _ _ sg se⟩

private noncomputable def marker (C u b j : V) : V :=
  eqn (iter 0 C j u) (iter 0 C b u)

private instance markerDef (C u b : V) : Language.DefinableFunction₁ ℒₒᵣ (marker C u b) := by
  unfold marker; arith_def

private theorem marker_sent (C u b j : V) (hc : OnlyVariable 0 C) (hu : Code.ClosedTerm u) :
    Sent (marker C u b j) := by
  have hb := closed_iter 0 C u hc hu b
  have hj := closed_iter 0 C u hc hu j
  intro x r; simp [marker, hb x r, hj x r]

private theorem actual_edge (C u b a i j : V) :
    contextEdge C u (iter 0 C a u) b i j =
      iffCode (marker C u b (j+a)) (marker C u b (j+i)) := by
  simp only [contextEdge, marker, iter_iter]

private theorem diag_guard (C u b a n : V) (hc : OnlyVariable 0 C) (hu : Code.ClosedTerm u) :
    HPr Γ (contextGuard C u (iter 0 C a u) b a n) := by
  have ht := closed_iter 0 C u hc hu a
  induction n using paInd
  · unfold contextGuard HPr; arith_def
  case z =>
    rw [guard_zero]
    exact ⟨_, identity_ok _ sentZeroEq⟩
  case step n ih =>
    have edge : HProof Γ (reflexive (marker C u b (n+a)))
      (contextEdge C u (iter 0 C a u) b a n) := by
      rw [actual_edge]; exact reflexive_ok _ (marker_sent C u b (n+a) hc hu)
    rw [guard_succ]
    by_cases hz : n=0
    · rw [if_pos hz]; exact ⟨_, edge⟩
    · rw [if_neg hz]
      obtain ⟨p, hp⟩ := ih
      exact ⟨_, conjoin_ok _ _ hp edge (guard_sent C u _ b a n hc hu ht)
        (edge_sent C u _ b a n hc hu ht)⟩

private theorem wrong (C u b a i : V) (hc : OnlyVariable 0 C) (hu : Code.ClosedTerm u)
    (ha : a < b) (hi : i < b) (hne : a ≠ i) {v : V} (sv : Sent v) :
    HPr Γ (imp (Code.and (contextAnchors C u b) (contextGuard C u (iter 0 C a u) b i (H b))) v) := by
  let Z := marker C u b
  let e := contextAnchors C u b
  let g := contextGuard C u (iter 0 C a u) b i (H b)
  let ctx := Code.and e g
  have hz (j : V) : Sent (Z j) := marker_sent C u b j hc hu
  have se : Sent e := sentAnd _ _ (hz b) (sentNeg _ (hz (b+factorial b)))
  have ht := closed_iter 0 C u hc hu a
  have sg : Sent g := guard_sent C u _ b i (H b) hc hu ht
  have sc : Sent ctx := sentAnd _ _ se sg
  have hbase : HPr Γ (imp ctx (Z b)) :=
    ⟨_, start_ok _ _ _ (projLeft_ok _ _ (hz b) (sentNeg _ (hz (b+factorial b)))) se sg (hz b)⟩
  have hedge (j : V) (hj : j < H b) :
      HPr Γ (imp ctx (iffCode (Z (j+a)) (Z (j+i)))) := by
    have h := project_guard (Γ := Γ) C u (iter 0 C a u) b i j (H b) hc hu ht hj
    rw [actual_edge] at h
    obtain ⟨p, hp⟩ := h
    exact ⟨_, trans_ok _ _ _ (projRight_ok _ _ se sg) hp sc sg (sentIff _ _ (hz _) (hz _))⟩
  have forward (j : V) (hj : j < H b) :
      HPr Γ (imp ctx (imp (Z (j+a)) (Z (j+i)))) := by
    obtain ⟨p, hp⟩ := hedge j hj
    exact ⟨_, trans_ok _ _ _ hp (projLeft_ok _ _ (sentImp _ _ (hz _) (hz _))
      (sentImp _ _ (hz _) (hz _))) sc (sentIff _ _ (hz _) (hz _)) (sentImp _ _ (hz _) (hz _) )⟩
  have backward (j : V) (hj : j < H b) :
      HPr Γ (imp ctx (imp (Z (j+i)) (Z (j+a)))) := by
    obtain ⟨p, hp⟩ := hedge j hj
    exact ⟨_, trans_ok _ _ _ hp (projRight_ok _ _ (sentImp _ _ (hz _) (hz _))
      (sentImp _ _ (hz _) (hz _))) sc (sentIff _ _ (hz _) (hz _)) (sentImp _ _ (hz _) (hz _) )⟩
  letI : Language.DefinableFunction₁ ℒₒᵣ Z := markerDef C u b
  obtain ⟨p, hp⟩ := TableShift.factorial_guarded_hpr (Γ := Γ) Z ctx sc hz ha hi hne hbase forward backward
  exact ⟨_, impossible_ok _ _ _ _ hp (projRight_ok _ _ (hz b) (sentNeg _ (hz (b+factorial b))))
    se sg (hz (b+factorial b)) sv⟩

/-- The actual literal context selector has the exact outer-disjunction law
on each sentence list whose arithmetic choices satisfy the paper's hypotheses.
This statement is about the original truth predicate. -/
theorem context_outer_law {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T) (snd : SndH T)
    (C u e s : V) (hc : OnlyVariable 0 C) (hu : Code.ClosedTerm u)
    (ends : value (iter 0 C (len s) u) ≠ value (iter 0 C (len s+factorial (len s)) u))
    (hs : SentSeq s)
    (admitted : ∀ i < len s, W (iter 0 C i u))
    (hv : ∀ i < len s, value (iter 0 C i u) = nth e i)
    (unq : ∀ i < len s, ∀ w, W w → value w = nth e i → w = iter 0 C i u) :
    T (Code.exQ 0 (Code.and (memberGuard (variableTerm 0) e (len s))
      (MatrixFold.matrix contextRowProgram (rowParameters C u (variableTerm 0) s) (len s))))
      ↔ ∃ i < len s, T (nth s i) := by
  let b := len s
  let prm (a : V) := rowParameters C u (iter 0 C a u) s
  have sg (a i : V) : Sent (contextGuard C u (iter 0 C a u) b i (H b)) :=
    guard_sent C u _ b i _ hc hu (closed_iter 0 C u hc hu a)
  have se : Sent (contextAnchors C u b) :=
    sentAnd _ _ (marker_sent C u b b hc hu) (sentNeg _ (marker_sent C u b (b+factorial b) hc hu))
  apply instance_outer wc cl snd contextRowProgram contextRowProgram _ C u e s prm hc hu ends hs
    (open_matrix_only C u s b hc hu hs) admitted hv unq
  · intro a ha j hj
    simp [prm, Code.sub_and, replace_guard C u _ (len s) j (H (len s)) hc hu, sentEntry hs j 0 _]
  · intro a ha j hj
    rw [show prm a = rowParameters C u (iter 0 C a u) s from rfl, contextRow_evaluation]
    exact sentAnd _ _ (sg a j) (sentEntry hs j)
  · intro a ha j hj
    rw [show prm a = rowParameters C u (iter 0 C a u) s from rfl, contextRow_evaluation]
    by_cases h : a=j
    · subst j; exact ⟨_, rowGood_ok _ _ _ se (sg a a) (sentEntry hs a)⟩
    · obtain ⟨p, hp⟩ := wrong (Γ := (0 : V)) C u b a j hc hu ha hj h (sentEntry hs a)
      exact ⟨_, rowBad_ok _ _ _ _ hp se (sg a j) (sentEntry hs j) (sentEntry hs a)⟩
  · intro a ha
    rw [show prm a = rowParameters C u (iter 0 C a u) s from rfl, contextRow_evaluation]
    obtain ⟨p, hp⟩ := diag_guard (Γ := (0 : V)) C u b a (H b) hc hu
    exact ⟨_, attach_ok _ _ hp (sg a a) (sentEntry hs a)⟩

end PropSnd.Witness.ContextSelector
