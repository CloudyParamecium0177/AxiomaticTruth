import PropSnd.Reflection.GlobalNamedFixedChart
import PropSnd.Reflection.FoundationNamedFormulaEnv

namespace PropSnd.Reflection

set_option maxHeartbeats 1500000
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- PA tabulates internally finite portions of every arithmetically
definable total function. The induction formula contains no truth. -/
theorem definable_rows (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] :
    ∀ n : V, ∃ s : V, len s = n ∧ ∀ i < n, nth s i = f i := by
  apply paInd
  · arith_def
  · exact ⟨0, by simp⟩
  · intro n hn
    obtain ⟨s, hl, ha⟩ := hn
    refine ⟨concat s (f n), by simp [hl], ?_⟩
    intro i hi
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
    · rw [concat_nth_lt _ _ (hl ▸ h), ha i h]
    · exact concat_nth_len' _ _ hl

/-- Arbitrary pure-arithmetic chart-row compilers, not just the older
Prog constructors, support internal strong truth induction. -/
theorem definable_truth_trace {T : V → Prop} (ind : ThetaInduction T)
    (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] (n : V)
    (step : ∀ i < n, (∀ j < i, T (f j)) → T (f i)) :
    ∀ i < n, T (f i) := by
  obtain ⟨s, hs, ha⟩ := definable_rows f n
  have h := strong_truth_trace ind s (by
    intro i hi ih
    rw [hs] at hi
    rw [ha i hi]
    exact step i hi fun j hj => ha j (hj.trans hi) ▸ ih j hj)
  intro i hi
  rw [← ha i hi]
  exact h i (hs.symm ▸ hi)


/-- Actual old-language open agreement code, not an auxiliary satisfaction
predicate. It can be closed uniformly over all named value slots. -/
noncomputable def foundationNNFOpen (w p : V) : V :=
  Code.iffCode (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p))
    (Code.neg (foundationEnvFormula w p))

private theorem dx_iff {D : V → V → Prop} (cs : CSClauses D) (p q e : V) :
    Dx D (Code.iffCode p q) e ↔ (Dx D p e ↔ Dx D q e) := by
  change Dx D (Code.and (Code.imp p q) (Code.imp q p)) e ↔ _
  rw [Dx_and cs, Dx_imp cs, Dx_imp cs]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩

theorem foundationNNFOpen_truth {T : V → Prop} (cl : Clauses T) (w e p : V) :
    Dx (Dof T) (foundationNNFOpen w p) e ↔
      (Dx (Dof T) (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p)) e ↔
        ¬Dx (Dof T) (foundationEnvFormula w p) e) := by
  have cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  rw [foundationNNFOpen, dx_iff cs, Dx_neg cs]

/-- If a common name bound covers both component decodings, original CT₀
truth of one sentence carries duality at every internal assignment. -/
theorem foundationNNFUniversal_truth {T : V → Prop} (cl : Clauses T)
    (ind : ThetaInduction T) (g w p : V)
    (hp : ∀ x r, g ≤ x → Code.replace x r (foundationEnvFormula w p) = foundationEnvFormula w p)
    (hn : ∀ x r, g ≤ x → Code.replace x r (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p)) =
      foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p)) :
    T (oldBoundClosure g (foundationNNFOpen w p)) ↔
      ∀ e, len e = g →
        (Dx (Dof T) (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p)) (namedEnv g e) ↔
          ¬Dx (Dof T) (foundationEnvFormula w p) (namedEnv g e)) := by
  rw [oldBoundClosure_valuations cl ind]
  · exact forall_congr' (fun e => imp_congr_right (fun _ => foundationNNFOpen_truth cl w _ p))
  · intro x r h
    simp [foundationNNFOpen, Code.iffCode, PropSnd.Sequent.Connectives.iff, Code.conn,
      PropSnd.Sequent.Connectives.imp, hn x r h, hp x r h]


/-- A support bound turns the quantified finite-decomposition chart into
quantification over all old environments, including ones with repeated
names and noncanonical domains. -/
theorem foundationNNFUniversal_truth_allEnv {T : V → Prop} (cl : Clauses T)
    (ind : ThetaInduction T) (g w p : V)
    (hp : ∀ x r, g ≤ x → Code.replace x r (foundationEnvFormula w p) = foundationEnvFormula w p)
    (hn : ∀ x r, g ≤ x → Code.replace x r (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p)) =
      foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p)) :
    T (oldBoundClosure g (foundationNNFOpen w p)) ↔
      ∀ e, (Dx (Dof T) (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p)) e ↔
          ¬Dx (Dof T) (foundationEnvFormula w p) e) := by
  rw [foundationNNFUniversal_truth cl ind g w p hp hn]
  constructor
  · intro h e
    haveI : Language.DefinableFunction₁ ℒₒᵣ (lookupE e) := by arith_def
    obtain ⟨a, ha, hs⟩ := definable_rows (lookupE e) g
    have eq (f : V) (hbound : ∀ x r, g ≤ x → Code.replace x r f = f) :
        Dx (Dof T) f (namedEnv g a) ↔ Dx (Dof T) f e := by
      apply Dx_congr
      intro i hi
      have hg : i < g := by
        by_contra h'
        exact ((freeIn_iff_zero _ _).mp hi) (hbound i 0 (le_of_not_gt h'))
      exact (namedEnv_lookup_lt hg).trans (hs i hg)
    exact (eq _ hn).symm.trans ((h a ha).trans (eq _ hp).not)
  · intro h e _
    exact h (namedEnv g e)


/-- The universal named readout itself is a pure arithmetic compiler, so
it may occur in a row family used by definable_truth_trace. -/
instance oldBoundClosure_definable : Language.DefinableFunction₂ ℒₒᵣ
    (oldBoundClosure : V → V → V) := by
  unfold oldBoundClosure namedOpenPrefix Code.allQ
  arith_def

instance foundationNNFOpen_definable : Language.DefinableFunction₂ ℒₒᵣ
    (foundationNNFOpen : V → V → V) := by
  unfold foundationNNFOpen Code.iffCode PropSnd.Sequent.Connectives.iff Code.conn
    PropSnd.Sequent.Connectives.imp
  arith_def


noncomputable def definableTable (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f]
    (n : V) : V := Classical.choose (definable_rows f n)

theorem definableTable_len (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] (n : V) :
    len (definableTable f n) = n := (Classical.choose_spec (definable_rows f n)).1

theorem definableTable_entry (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f]
    {n i : V} (hi : i < n) : nth (definableTable f n) i = f i :=
  (Classical.choose_spec (definable_rows f n)).2 i hi

theorem definableTable_eq_iff (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] (n s : V) :
    s = definableTable f n ↔ len s = n ∧ ∀ i < n, nth s i = f i := by
  constructor
  · rintro rfl
    exact ⟨definableTable_len f n, fun _ hi => definableTable_entry f hi⟩
  · rintro ⟨hlen, ha⟩
    exact nth_ext' n hlen (definableTable_len f n)
      (fun i hi => (ha i hi).trans (definableTable_entry f hi).symm)


instance definableTable_definable (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] :
    Language.DefinableFunction₁ ℒₒᵣ (definableTable f) := by
  have d : Language.DefinableRel ℒₒᵣ (fun s n : V => len s = n ∧ ∀ i < n, nth s i = f i) := by
    arith_def
  exact d.of_iff (fun v => (definableTable_eq_iff f (v 1) (v 0)))

private instance negRow_Def (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] :
    Language.DefinableFunction₁ ℒₒᵣ (fun i => Code.neg (f i)) := by
  unfold Code.neg
  arith_def

/-- Exact simultaneous truth of all arithmetically generated rows, including
externally nonstandard many. -/
noncomputable def definableBox (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f]
    (n : V) : V := Code.neg (D (definableTable (fun i => Code.neg (f i)) n))

theorem definableBox_truth {T : V → Prop} (cl : Clauses T) (od : OuterDisj T)
    (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] (n : V)
    (legal : ∀ i < n, Code.Sent (f i)) : T (definableBox f n) ↔ ∀ i < n, T (f i) := by
  let s := definableTable (fun i => Code.neg (f i)) n
  have hs : len s = n := definableTable_len _ _
  have hrow : ∀ i < len s, Code.Sent (nth s i) := by
    intro i hi
    rw [hs] at hi
    rw [definableTable_entry _ hi]
    exact sentNeg _ (legal i hi)
  change T (Code.neg (D s)) ↔ _
  rw [cl.neg _ (sentD s hrow), od s hrow, hs]
  push Not
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  rw [definableTable_entry _ hi, cl.neg _ (legal i hi), not_not]


theorem definableBox_sent (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] (n : V)
    (legal : ∀ i < n, Code.Sent (f i)) : Code.Sent (definableBox f n) := by
  apply sentNeg
  apply sentD
  intro i hi
  rw [definableTable_len] at hi
  rw [definableTable_entry _ hi]
  exact sentNeg _ (legal i hi)

/-- Parameterized arithmetic chart family; the table remains uniquely
defined in PA even when both its length and its parameter vary. -/
noncomputable def definableBoxFamily (f : V → V → V)
    [Language.DefinableFunction₂ ℒₒᵣ f] (n x : V) : V := by
  letI : Language.DefinableFunction₁ ℒₒᵣ (f x) := by arith_def
  exact definableBox (f x) n

private noncomputable def paramTable (f : V → V → V)
    [Language.DefinableFunction₂ ℒₒᵣ f] (n x : V) : V := by
  letI : Language.DefinableFunction₁ ℒₒᵣ (fun i => Code.neg (f x i)) := by
    unfold Code.neg
    arith_def
  exact definableTable (fun i => Code.neg (f x i)) n

private instance paramTable_def (f : V → V → V) [Language.DefinableFunction₂ ℒₒᵣ f] :
    Language.DefinableFunction₂ ℒₒᵣ (paramTable f) := by
  have d : Language.DefinableRel₃ ℒₒᵣ
      (fun s n x : V => len s = n ∧ ∀ i < n, nth s i = Code.neg (f x i)) := by
    unfold Code.neg
    arith_def
  apply d.of_iff
  intro v
  letI : Language.DefinableFunction₁ ℒₒᵣ (fun i => Code.neg (f (v 2) i)) := by
    unfold Code.neg
    arith_def
  exact (definableTable_eq_iff (fun i => Code.neg (f (v 2) i)) (v 1) (v 0))

instance definableBoxFamily_def (f : V → V → V) [Language.DefinableFunction₂ ℒₒᵣ f] :
    Language.DefinableFunction₂ ℒₒᵣ (definableBoxFamily f) := by
  change Language.DefinableFunction₂ ℒₒᵣ (fun n x => Code.neg (D (paramTable f n x)))
  unfold Code.neg D
  arith_def

theorem definableBoxFamily_truth {T : V → Prop} (cl : Clauses T) (od : OuterDisj T)
    (f : V → V → V) [Language.DefinableFunction₂ ℒₒᵣ f] (n x : V)
    (legal : ∀ i < n, Code.Sent (f x i)) :
    T (definableBoxFamily f n x) ↔ ∀ i < n, T (f x i) := by
  letI : Language.DefinableFunction₁ ℒₒᵣ (f x) := by arith_def
  exact definableBox_truth cl od (f x) n legal

end PropSnd.Reflection
