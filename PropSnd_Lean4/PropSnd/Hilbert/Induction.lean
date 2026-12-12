import PropSnd.Hilbert.Outer

/-!
# Round 2: from an outer disjunction to bounded induction (Lemma 3.1)

Lemma 3.1 of the full paper (core proof §2) assumes only the atomic and Boolean
clauses and a PA-provably total sentence constructor satisfying (od). The
original files `Sequential.lean` and `Bounded.lean` prove these steps from the
full `TruthLaws`, which includes the LK soundness principle. Here the same
proofs run from `AtomBool T` (the value clause and the Boolean clauses; no
quantifier clause) and `OuterDisj T` alone. Hilbert Snd therefore enters only
through `exactDisjunctionH`. Typing is not used: truth atoms are read as `T_s`.

* `sequentialInductionOD`: sequential induction along every internal sentence list.
* `compile_sentence`, `paCompileTotal`: for each fixed standard bounded formula `φ`,
  the arithmetic translation `F_φ = φ.compile` (the original Kotlarski–Cieśliński
  translation `BFormula.compile`) is total and single-valued and outputs only legal
  sentences, as a theorem of PA.
* `compile_specOD`: the translation is correct, `T(F_φ(e)) ↔ φ(e)`, where truth atoms
  of `φ` mean `T_s`.
* `boundedInductionOD`: the induction scheme for every standard bounded formula,
  with parameters from the model. It uses sequential induction, never PA induction
  on a formula containing `T`.

Translation (see gap G5 in the round-1 report; the author accepted it as an
alternative proof): an arithmetic atom is sent to the fixed code of `0=0` or
`¬(0=0)` according to its value, and `<` is a primitive atom of `BFormula`.
Because `BFormula.compile` refers to private helpers, the equations below are
stated by `rfl`.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Sequential induction from (od) -/

def rowStepH : Program :=
  .neg (.disj (.entry Program.par Program.k) (.call (.selector .arg) Program.acc))

/-- The coded initial segment `(¬r_h)_{h<j}` of the auxiliary rows. -/
noncomputable def negPrefixH (s j : V) := Program.tab rowStepH j s
/-- The auxiliary row `r_j = u_j ∨ D((¬r_h)_{h<j})`. -/
noncomputable def auxRowH (s j : V) := Code.or (nth s j) (D (negPrefixH s j))

theorem negPrefixH_succ (s j : V) :
    negPrefixH s (j+1) = concat (negPrefixH s j) (Code.neg (auxRowH s j)) := by
  simp [negPrefixH,Program.tab_succ,rowStepH,auxRowH,D,Program.par,Program.k,Program.acc]

theorem negPrefixH_entry (s j h : V) (lt : h < j) :
    nth (negPrefixH s j) h = Code.neg (auxRowH s h) := by
  rw [negPrefixH,Program.tab_entry _ _ _ _ lt]
  simp [rowStepH,auxRowH,D,negPrefixH,Program.par,Program.k,Program.acc]

theorem len_negPrefixH (s j : V) : len (negPrefixH s j) = j := Program.len_tab _ _ _

theorem negPrefixH_closed {s : V} (hs : SentSeq s) (j : V) : SentSeq (negPrefixH s j) := by
  induction j using paInd
  · unfold negPrefixH; arith_def
  case z => simp [negPrefixH,SentSeq]
  case step j ih =>
    intro i hi
    have le : i ≤ j := lt_succ_iff_le.mp (by simpa [len_negPrefixH] using hi)
    rcases lt_or_eq_of_le le with h | rfl
    · rw [negPrefixH_succ,concat_nth_lt _ _ (by simpa [len_negPrefixH] using h)]
      exact ih i (by simpa [len_negPrefixH] using h)
    · rw [negPrefixH_succ,concat_nth_len' _ _ (len_negPrefixH s i)]
      exact sentNeg _ (sentOr _ _ (sentEntry hs _) (sentD _ ih))

/-- Sequential induction along every internally coded list of sentences, from
the Boolean clauses and (od) only (the value clause is not used). The only PA induction concerns syntax. -/
theorem sequentialInductionOD {T : V → Prop} (cl : AtomBool T) (od : OuterDisj T)
    (s : V) (hs : SentSeq s)
    (initial : T (nth s 0)) (step : ∀ i, i+1 < len s → T (nth s i) → T (nth s (i+1))) :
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
  apply PropSnd.Outer.sequentialOfTruthRecursion g (fun i => T (nth s i.val))
    (fun i => T (auxRowH s i.val)) ?_ initial ?_ ⟨j,hj⟩
  · intro i
    change T (Code.or (nth s i.val) (D (negPrefixH s i.val))) ↔
      T (nth s i.val) ∨ ∃ h : I, h.val < i.val ∧ ¬T (auxRowH s h.val)
    rw [cl.disj (sentEntry hs _) (sentD _ (negPrefixH_closed hs _)),
      od _ (negPrefixH_closed hs _)]
    apply or_congr_right
    constructor
    · rintro ⟨h,lt,good⟩
      have hi : h < i.val := by simpa [len_negPrefixH] using lt
      rw [negPrefixH_entry _ _ _ hi] at good
      exact ⟨⟨h,hi.trans i.property⟩,hi,
        (cl.neg _ (sentOr _ _ (sentEntry hs _) (sentD _ (negPrefixH_closed hs _)))).mp good⟩
    · rintro ⟨h,lt,bad⟩
      have hi : h.val < i.val := lt
      refine ⟨h.val,by simpa [len_negPrefixH] using hi,?_⟩
      rw [negPrefixH_entry _ _ _ hi]
      exact (cl.neg _ (sentOr _ _ (sentEntry hs _) (sentD _ (negPrefixH_closed hs _)))).mpr bad
  · intro i k eq good
    change k.val=i.val+1 at eq
    rw [eq]; exact step _ (eq ▸ k.property) good

/-! ### The translation `BFormula.compile` -/

/-- The original translation, case by case (definitional unfolding). -/
theorem compile_eqt (t u : BTerm k) : (BFormula.eqt t u).compile =
    Program.condEq (.testEq t.compile u.compile) .one (.eqn .zero .zero) (.neg (.eqn .zero .zero)) := rfl
theorem compile_less (t u : BTerm k) : (BFormula.less t u).compile =
    Program.condEq (.testLt t.compile u.compile) .one (.eqn .zero .zero) (.neg (.eqn .zero .zero)) := rfl
theorem compile_truth (t : BTerm k) : (BFormula.truth t).compile =
    .condEq (.call .sentenceTest t.compile) .one t.compile (.neg (.eqn .zero .zero)) := rfl
theorem compile_neg (p : BFormula k) : (BFormula.neg p).compile = .neg p.compile := rfl
theorem compile_conj (p q : BFormula k) : (BFormula.conj p q).compile = .conj p.compile q.compile := rfl
/-- The argument of the selector at index `i` is `F_p` at the valuation `i ∷ e`. -/
def atIndexH (p : Program) := Program.call p (.plus (.pair Program.k Program.par) .one)
theorem compile_exLt (t : BTerm k) (p : BFormula (k+1)) : (BFormula.exLt t p).compile =
    .call (.selector .arg) (.table (atIndexH p.compile) t.compile .arg) := rfl

theorem atIndexH_nth (p : Program) (n e i : V) (hi : i<n) :
    nth (Program.tab (atIndexH p) n e) i = p.eval (adjoin i e) := by
  rw [Program.tab_entry _ _ _ _ hi]
  simp [atIndexH,Program.k,Program.par,adjoin_def]

theorem table_eval (f n param : Program) (x : V) :
    (Program.table f n param).eval x = Program.tab f (n.eval x) (param.eval x) := rfl

private theorem bitValue (p : Program) (e : V) :
    (Program.condEq p .one (.eqn .zero .zero) (.neg (.eqn .zero .zero))).eval e =
      if p.eval e = 1 then (zeroEq : V) else Code.neg zeroEq := by
  by_cases h : p.eval e = 1 <;> simp [h, zeroEq]

/-- Every output of the translation is a legal sentence code. No truth predicate
is involved. -/
theorem compile_sentence (φ : BFormula k) (e : V) : Sent (φ.compile.eval e) := by
  induction φ generalizing e with
  | eqt t u =>
    rw [compile_eqt, bitValue]; split
    · exact sentZeroEq
    · exact sentNeg _ sentZeroEq
  | less t u =>
    rw [compile_less, bitValue]; split
    · exact sentZeroEq
    · exact sentNeg _ sentZeroEq
  | truth t =>
    rw [compile_truth]
    by_cases h : Sent (t.compile.eval e)
    · simp [h]
    · simpa [h, zeroEq] using sentNeg _ (sentZeroEq (V := V))
  | neg p ih => rw [compile_neg, interp_neg]; exact sentNeg _ (ih e)
  | conj p q ip iq => rw [compile_conj, interp_conj]; exact sentAnd _ _ (ip e) (iq e)
  | exLt t p ih =>
    rw [compile_exLt, Program.eval_call, table_eval]
    change Sent (D (Program.tab (atIndexH p.compile) (t.compile.eval e) e))
    apply sentD
    intro i hi
    rw [Program.len_tab] at hi
    rw [atIndexH_nth _ _ _ _ hi]
    exact ih _

/-- For each fixed standard bounded formula `φ`, PA proves that its translation
`F_φ` is total and single-valued and has only legal sentence values. -/
def compileTotalSentence (φ : BFormula k) : Sentence ℒₒᵣ :=
  let graph := φ.compile.graph
  “∀ e, ∃ f, !graph f e ∧ (∀ g, !graph g e → g = f) ∧ !sentenceDef f”

theorem paCompileTotal (φ : BFormula k) : 𝗣𝗔 ⊢ compileTotalSentence φ := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simpa [compileTotalSentence, models_iff, (Program.impl (V := M) φ.compile).spec.iff] using
    (compile_sentence (V := M) φ)

/-- Correctness of the translation, display (3) of the core proof, from the atomic
and Boolean clauses and (od) only. Truth atoms of `φ` are read as `T_s`. -/
theorem compile_specOD {T : V → Prop} (cl : AtomBool T) (od : OuterDisj T)
    (φ : BFormula k) (e : V) : T (φ.compile.eval e) ↔ φ.holds T e := by
  have bad : ¬ T (Code.neg (zeroEq : V)) :=
    (cl.neg _ sentZeroEq).not.mpr (Classical.not_not.mpr cl.atomTrue)
  induction φ generalizing e with
  | eqt t u =>
    rw [compile_eqt, bitValue]
    by_cases h : t.compile.eval e = u.compile.eval e
    · simpa [h, BFormula.holds, BTerm.val] using cl.atomTrue
    · simpa [h, BFormula.holds, BTerm.val] using bad
  | less t u =>
    rw [compile_less, bitValue]
    by_cases h : t.compile.eval e < u.compile.eval e
    · simpa [h, BFormula.holds, BTerm.val] using cl.atomTrue
    · simpa [h, BFormula.holds, BTerm.val] using bad
  | truth t =>
    rw [compile_truth]
    by_cases h : Sent (t.val e)
    · simp [BFormula.holds, Ts, BTerm.val, show Sent (t.compile.eval e) from h]
    · simpa [BFormula.holds, Ts, BTerm.val, show ¬Sent (t.compile.eval e) from h, zeroEq] using bad
  | neg p ih =>
    rw [compile_neg, interp_neg]
    exact (cl.neg _ (compile_sentence p e)).trans (ih e).not
  | conj p q ip iq =>
    rw [compile_conj, interp_conj]
    exact (cl.and _ _ (compile_sentence p e) (compile_sentence q e)).trans (and_congr (ip e) (iq e))
  | exLt t p ih =>
    let s := Program.tab (atIndexH p.compile) (t.val e) e
    have lenS : len s=t.val e := Program.len_tab ..
    have entry (i : V) (hi : i<t.val e) : nth s i=p.compile.eval (adjoin i e) := atIndexH_nth _ _ _ _ hi
    have legal : SentSeq s := by
      intro i hi; rw [lenS] at hi; rw [entry _ hi]; exact compile_sentence _ _
    rw [compile_exLt, Program.eval_call, table_eval]
    change T (D s) ↔ ∃ i < t.val e, p.holds T (adjoin i e)
    rw [od s legal, lenS]
    exact exists_congr (fun i => and_congr_right (fun hi => by rw [entry _ hi]; exact ih (adjoin i e)))

/-- The bounded induction scheme for `T_s` (one instance per standard `φ`), from the
atomic and Boolean clauses and (od). Parameter valuations are arbitrary elements
of the model. -/
theorem boundedInductionOD {T : V → Prop} (cl : AtomBool T) (od : OuterDisj T)
    (φ : BFormula (k+1)) (params : V)
    (initial : φ.holds T (adjoin 0 params))
    (step : ∀ i : V, φ.holds T (adjoin i params) → φ.holds T (adjoin (i+1) params)) :
    ∀ i : V, φ.holds T (adjoin i params) := by
  intro b
  let s := Program.tab (atIndexH φ.compile) (b+1) params
  have lenS : len s=b+1 := Program.len_tab ..
  have row (i : V) (hi : i<len s) : Sent (nth s i) ∧ (T (nth s i) ↔ φ.holds T (adjoin i params)) := by
    rw [show nth s i = _ from atIndexH_nth φ.compile _ params i (lenS ▸ hi)]
    exact ⟨compile_sentence φ _, compile_specOD cl od φ _⟩
  have pos : (0:V)<len s := by simp [lenS]
  have last : b<len s := by simp [lenS]
  apply (row b last).2.mp
  apply sequentialInductionOD cl od s (fun i hi => (row i hi).1) ((row 0 pos).2.mpr initial) _ b last
  intro i hi good
  exact (row _ hi).2.mpr (step i ((row i (lt_trans (by simp) hi)).2.mp good))

/-- Clauses and Hilbert Snd give the bounded induction scheme for `T_s`. -/
theorem boundedInductionH {T : V → Prop} (cl : Clauses T) (snd : SndH T)
    (φ : BFormula (k+1)) (params : V)
    (initial : φ.holds T (adjoin 0 params))
    (step : ∀ i : V, φ.holds T (adjoin i params) → φ.holds T (adjoin (i+1) params)) :
    ∀ i : V, φ.holds T (adjoin i params) :=
  boundedInductionOD cl.toAtomBool (exactDisjunctionH cl snd) φ params initial step

end PropSnd.Hilbert
