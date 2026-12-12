import PropSnd.Hilbert.Induction
import PropSnd.Hilbert.Reverse

/-!
# Round 3: Lemma 3.1 for an arbitrary sentence constructor

Full paper Lemma 3.1 (`outer-induction`): over PA with the Boolean clauses, a
PA-provably total sentence constructor satisfying (`eq:outer`) gives bounded
truth induction. Round 2 proved this for the fixed numeral-shift constructor `D`
(`Induction.lean`). Here the constructor is a parameter.

An `Apparatus` consists of three programs of the project's `Program` language:

* `d`: the outer disjunction, from internal sentence lists to sentence codes;
* `tt`, `ff`: a true and a false sentence code (used for arithmetic atoms and for
  illegal values of truth atoms).

Scope: the constructor ranges over the functions given by `Program` terms. Every
such function is defined in every model of PA by its `Σ₁` graph
(`Program.graph`), hence PA-provably total; the class is closed under composition,
pairing, sequence operations, definition by cases and primitive recursion
(`recN`, `tab`, `byCode`). It is not claimed to contain every PA-provably total
function.

Hypotheses (model level, in an arbitrary model of PA, for an arbitrary `T`):

* `Apparatus.Legal`: the outputs of `d` on sentence lists, and the values of `tt`
  and `ff`, are sentence codes. These conditions do not mention `T`.
* `Apparatus.Good`: the Boolean clauses, (od) for `d`, `T(tt)` and `¬T(ff)`.

No value clause, quantifier clause, typing or regularity is assumed. The round-2
translation is the instance `selectorApparatus` (`compileWith_selector`): there
`tt`, `ff` are `0=0`, `¬(0=0)`, and `T(0=0)` comes from the value clause.

Results: sequential induction (`sequentialInduction`), the translation is total
with legal outputs in PA (`paCompileWithTotal`) and correct (`compileWith_spec`),
and bounded induction for `T_s` (`boundedInduction`) and, with typing, for `T`
(`boundedInductionRaw`). As in the paper, induction over the nonstandard index
uses sequential induction; PA induction is used only on syntax.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

/-- The data of the generalized Lemma 3.1. -/
structure Apparatus where
  /-- The outer disjunction on internal sentence lists. -/
  d : Program
  /-- A true sentence code. -/
  tt : Program
  /-- A false sentence code. -/
  ff : Program

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem BooleanClauses.disj {P : V → Prop} (bc : BooleanClauses P) {p q : V}
    (hp : Sent p) (hq : Sent q) : P (Code.or p q) ↔ P p ∨ P q := by
  change P (Code.neg (Code.and (Code.neg p) (Code.neg q))) ↔ _
  rw [bc.neg _ (sentAnd _ _ (sentNeg _ hp) (sentNeg _ hq)), bc.and _ _ (sentNeg _ hp) (sentNeg _ hq),
    bc.neg _ hp, bc.neg _ hq]
  tauto

namespace Apparatus

/-- The conditions on the apparatus that do not mention `T`. -/
structure Legal (A : Apparatus) (V : Type*) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] : Prop where
  d : ∀ s : V, SentSeq s → Sent (A.d.eval s)
  tt : ∀ x : V, Sent (A.tt.eval x)
  ff : ∀ x : V, Sent (A.ff.eval x)

/-- The truth conditions of Lemma 3.1: the Boolean clauses, (od) for `d`, and the
truth values of `tt` and `ff`. -/
structure Good (A : Apparatus) (T : V → Prop) : Prop where
  boolean : BooleanClauses T
  od : ∀ s, SentSeq s → (T (A.d.eval s) ↔ ∃ i < len s, T (nth s i))
  tt : ∀ x, T (A.tt.eval x)
  ff : ∀ x, ¬ T (A.ff.eval x)

/-! ### Sequential induction -/

def rowStep (A : Apparatus) : Program :=
  .neg (.disj (.entry Program.par Program.k) (.call A.d Program.acc))

/-- The coded initial segment `(¬r_h)_{h<j}`. -/
noncomputable def negPrefix (A : Apparatus) (s j : V) := Program.tab A.rowStep j s
/-- The auxiliary row `r_j = u_j ∨ d((¬r_h)_{h<j})`. -/
noncomputable def auxRow (A : Apparatus) (s j : V) := Code.or (nth s j) (A.d.eval (A.negPrefix s j))

variable (A : Apparatus)

theorem negPrefix_succ (s j : V) :
    A.negPrefix s (j+1) = concat (A.negPrefix s j) (Code.neg (A.auxRow s j)) := by
  simp [negPrefix, Program.tab_succ, rowStep, auxRow, Program.par, Program.k, Program.acc]

theorem negPrefix_entry (s j h : V) (lt : h < j) :
    nth (A.negPrefix s j) h = Code.neg (A.auxRow s h) := by
  rw [negPrefix, Program.tab_entry _ _ _ _ lt]
  simp [rowStep, auxRow, negPrefix, Program.par, Program.k, Program.acc]

theorem len_negPrefix (s j : V) : len (A.negPrefix s j) = j := Program.len_tab _ _ _

variable {A}

theorem negPrefix_closed (hL : A.Legal V) {s : V} (hs : SentSeq s) (j : V) :
    SentSeq (A.negPrefix s j) := by
  induction j using paInd
  · unfold negPrefix; arith_def
  case z => simp [negPrefix, SentSeq]
  case step j ih =>
    intro i hi
    have le : i ≤ j := lt_succ_iff_le.mp (by simpa [len_negPrefix] using hi)
    rcases lt_or_eq_of_le le with h | rfl
    · rw [negPrefix_succ, concat_nth_lt _ _ (by simpa [len_negPrefix] using h)]
      exact ih i (by simpa [len_negPrefix] using h)
    · rw [negPrefix_succ, concat_nth_len' _ _ (len_negPrefix A s i)]
      exact sentNeg _ (sentOr _ _ (sentEntry hs _) (hL.d _ ih))

/-- Sequential induction along every internal sentence list (any, possibly
nonstandard, length), from the Boolean clauses and (od). -/
theorem sequentialInduction {T : V → Prop} (hL : A.Legal V) (hG : A.Good T)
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
  have rowSent (i : V) : Sent (A.auxRow s i) :=
    sentOr _ _ (sentEntry hs _) (hL.d _ (negPrefix_closed hL hs _))
  apply PropSnd.Outer.sequentialOfTruthRecursion g (fun i => T (nth s i.val))
    (fun i => T (A.auxRow s i.val)) ?_ initial ?_ ⟨j,hj⟩
  · intro i
    change T (Code.or (nth s i.val) (A.d.eval (A.negPrefix s i.val))) ↔
      T (nth s i.val) ∨ ∃ h : I, h.val < i.val ∧ ¬T (A.auxRow s h.val)
    rw [hG.boolean.disj (sentEntry hs _) (hL.d _ (negPrefix_closed hL hs _)),
      hG.od _ (negPrefix_closed hL hs _)]
    apply or_congr_right
    constructor
    · rintro ⟨h,lt,good⟩
      have hi : h < i.val := by simpa [len_negPrefix] using lt
      rw [negPrefix_entry _ _ _ _ hi] at good
      exact ⟨⟨h,hi.trans i.property⟩,hi, (hG.boolean.neg _ (rowSent h)).mp good⟩
    · rintro ⟨h,lt,bad⟩
      have hi : h.val < i.val := lt
      refine ⟨h.val,by simpa [len_negPrefix] using hi,?_⟩
      rw [negPrefix_entry _ _ _ _ hi]
      exact (hG.boolean.neg _ (rowSent _)).mpr bad
  · intro i k eq good
    change k.val=i.val+1 at eq
    rw [eq]; exact step _ (eq ▸ k.property) good

/-! ### The translation -/

/-- Evaluate a program on the valuation extended by a new first entry `i`. -/
def atIdx (p : Program) := Program.call p (.plus (.pair Program.k Program.par) .one)

variable (A) in
/-- The Kotlarski–Cieśliński translation with the apparatus `A`: arithmetic atoms go
to `tt` or `ff` by their value, a truth atom to its argument if that is a sentence
code and to `ff` otherwise, bounded `∃` to `d` applied to the list of instances. -/
def compileWith : BFormula k → Program
  | .eqt t u => .condEq (.testEq t.compile u.compile) .one A.tt A.ff
  | .less t u => .condEq (.testLt t.compile u.compile) .one A.tt A.ff
  | .truth t => .condEq (.call .sentenceTest t.compile) .one t.compile A.ff
  | .neg p => .neg (compileWith p)
  | .conj p q => .conj (compileWith p) (compileWith q)
  | .exLt t p => .call A.d (.table (atIdx (compileWith p)) t.compile .arg)

theorem atIdx_nth (p : Program) (n e i : V) (hi : i<n) :
    nth (Program.tab (atIdx p) n e) i = p.eval (adjoin i e) := by
  rw [Program.tab_entry _ _ _ _ hi]
  simp [atIdx, Program.k, Program.par, adjoin_def]

/-- Every output of the translation is a sentence code (no truth predicate involved). -/
theorem compileWith_sentence (hL : A.Legal V) (φ : BFormula k) (e : V) :
    Sent ((A.compileWith φ).eval e) := by
  induction φ generalizing e with
  | eqt t u =>
    simp only [compileWith, Program.eval_condEq, Program.eval_one]; split
    · exact hL.tt _
    · exact hL.ff _
  | less t u =>
    simp only [compileWith, Program.eval_condEq, Program.eval_one]; split
    · exact hL.tt _
    · exact hL.ff _
  | truth t =>
    simp only [compileWith, Program.eval_condEq, Program.eval_one, Program.eval_call]; split
    · next h => exact (Program.sentencePass _).mp h
    · exact hL.ff _
  | neg p ih => simp only [compileWith, interp_neg]; exact sentNeg _ (ih e)
  | conj p q ip iq => simp only [compileWith, interp_conj]; exact sentAnd _ _ (ip e) (iq e)
  | exLt t p ih =>
    simp only [compileWith, Program.eval_call, table_eval]
    apply hL.d
    intro i hi
    rw [Program.len_tab] at hi
    rw [atIdx_nth _ _ _ _ hi]
    exact ih _

/-- PA proves totality, single-valuedness and legality of the translation of each
fixed standard bounded formula, for an apparatus that is legal in every model of PA. -/
def compileWithTotalSentence (A : Apparatus) (φ : BFormula k) : Sentence ℒₒᵣ :=
  let graph := (A.compileWith φ).graph
  “∀ e, ∃ f, !graph f e ∧ (∀ g, !graph g e → g = f) ∧ !sentenceDef f”

theorem paCompileWithTotal (hL : ∀ (M : Type) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔], A.Legal M)
    (φ : BFormula k) : 𝗣𝗔 ⊢ A.compileWithTotalSentence φ := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simpa [compileWithTotalSentence, models_iff, (Program.impl (V := M) (A.compileWith φ)).spec.iff] using
    (compileWith_sentence (V := M) (hL M) φ)

/-- Correctness of the translation (`eq:translation`), truth atoms read as `T_s`. -/
theorem compileWith_spec {T : V → Prop} (hL : A.Legal V) (hG : A.Good T)
    (φ : BFormula k) (e : V) : T ((A.compileWith φ).eval e) ↔ φ.holds T e := by
  induction φ generalizing e with
  | eqt t u =>
    simp only [compileWith, Program.eval_condEq, Program.eval_one, Program.eqPass]
    by_cases h : t.compile.eval e = u.compile.eval e
    · simpa [h, BFormula.holds, BTerm.val] using hG.tt e
    · simpa [h, BFormula.holds, BTerm.val] using hG.ff e
  | less t u =>
    simp only [compileWith, Program.eval_condEq, Program.eval_one, Program.ltPass]
    by_cases h : t.compile.eval e < u.compile.eval e
    · simpa [h, BFormula.holds, BTerm.val] using hG.tt e
    · simpa [h, BFormula.holds, BTerm.val] using hG.ff e
  | truth t =>
    simp only [compileWith, Program.eval_condEq, Program.eval_one, Program.eval_call,
      Program.sentencePass]
    by_cases h : Sent (t.val e)
    · simp [BFormula.holds, Ts, BTerm.val, show Sent (t.compile.eval e) from h]
    · simpa [BFormula.holds, Ts, BTerm.val, show ¬Sent (t.compile.eval e) from h] using hG.ff e
  | neg p ih =>
    simp only [compileWith, interp_neg]
    exact (hG.boolean.neg _ (compileWith_sentence hL p e)).trans (ih e).not
  | conj p q ip iq =>
    simp only [compileWith, interp_conj]
    exact (hG.boolean.and _ _ (compileWith_sentence hL p e) (compileWith_sentence hL q e)).trans
      (and_congr (ip e) (iq e))
  | exLt t p ih =>
    let s := Program.tab (atIdx (A.compileWith p)) (t.val e) e
    have lenS : len s = t.val e := Program.len_tab ..
    have entry (i : V) (hi : i < t.val e) : nth s i = (A.compileWith p).eval (adjoin i e) :=
      atIdx_nth _ _ _ _ hi
    have legal : SentSeq s := by
      intro i hi; rw [lenS] at hi; rw [entry _ hi]; exact compileWith_sentence hL _ _
    simp only [compileWith, Program.eval_call, table_eval]
    change T (A.d.eval s) ↔ ∃ i < t.val e, p.holds T (adjoin i e)
    rw [hG.od s legal, lenS]
    exact exists_congr (fun i => and_congr_right (fun hi => by rw [entry _ hi]; exact ih (adjoin i e)))

/-- Lemma 3.1 (generalized), `T_s` reading: the bounded induction instance of every
fixed standard bounded formula, with arbitrary (possibly nonstandard) parameters. -/
theorem boundedInduction {T : V → Prop} (hL : A.Legal V) (hG : A.Good T)
    (φ : BFormula (k+1)) (params : V)
    (initial : φ.holds T (adjoin 0 params))
    (step : ∀ i : V, φ.holds T (adjoin i params) → φ.holds T (adjoin (i+1) params)) :
    ∀ i : V, φ.holds T (adjoin i params) := by
  intro b
  let s := Program.tab (atIdx (A.compileWith φ)) (b+1) params
  have lenS : len s = b+1 := Program.len_tab ..
  have row (i : V) (hi : i < len s) :
      Sent (nth s i) ∧ (T (nth s i) ↔ φ.holds T (adjoin i params)) := by
    rw [show nth s i = _ from atIdx_nth (A.compileWith φ) _ params i (lenS ▸ hi)]
    exact ⟨compileWith_sentence hL φ _, compileWith_spec hL hG φ _⟩
  have pos : (0:V) < len s := by simp [lenS]
  have last : b < len s := by simp [lenS]
  apply (row b last).2.mp
  apply sequentialInduction hL hG s (fun i hi => (row i hi).1) ((row 0 pos).2.mpr initial) _ b last
  intro i hi good
  exact (row _ hi).2.mpr (step i ((row i (lt_trans (by simp) hi)).2.mp good))

/-- Lemma 3.1 (generalized) for the original predicate: with typing, `T` and `T_s`
agree, so the raw truth atoms have the same reading. -/
theorem boundedInductionRaw {T : V → Prop} (hL : A.Legal V) (hG : A.Good T)
    (typ : ∀ e, T e → Sent e) (φ : BFormula (k+1)) (params : V)
    (initial : φ.holdsRaw T (adjoin 0 params))
    (step : ∀ i : V, φ.holdsRaw T (adjoin i params) → φ.holdsRaw T (adjoin (i+1) params)) :
    ∀ i : V, φ.holdsRaw T (adjoin i params) := by
  have agree : ∀ x, Ts T x ↔ T x := fun x => ⟨fun h => h.2, fun h => ⟨typ x h, h⟩⟩
  have read : ∀ e, φ.holdsRaw T e ↔ φ.holds T e := fun e =>
    ((holds_iff_holdsRaw T φ e).trans (holdsRaw_congr agree φ e)).symm
  intro x
  simp only [read] at initial step ⊢
  exact boundedInduction hL hG φ params initial step x

/-! ### The round-2 translation as an instance -/

/-- The apparatus of round 2: the numeral-shift selector `D`, and `0=0`, `¬(0=0)`. -/
def selectorApparatus : Apparatus := ⟨.selector .arg, .eqn .zero .zero, .neg (.eqn .zero .zero)⟩

theorem compileWith_selector (φ : BFormula k) : selectorApparatus.compileWith φ = φ.compile := by
  induction φ with
  | eqt t u => rfl
  | less t u => rfl
  | truth t => rfl
  | neg p ih => simp only [compileWith, ih]; rfl
  | conj p q ip iq => simp only [compileWith, ip, iq]; rfl
  | exLt t p ih => simp only [compileWith, ih]; rfl

theorem selectorApparatus_legal : selectorApparatus.Legal V where
  d s hs := sentD s hs
  tt _ := by simpa [selectorApparatus, zeroEq] using sentZeroEq (V := V)
  ff _ := by simpa [selectorApparatus, zeroEq] using sentNeg _ (sentZeroEq (V := V))

/-- For the round-2 apparatus, `Good` follows from the value and Boolean clauses
and (od) for `D`. -/
theorem selectorApparatus_good {T : V → Prop} (cl : AtomBool T) (od : OuterDisj T) :
    selectorApparatus.Good T where
  boolean := ⟨cl.neg, cl.and⟩
  od s hs := od s hs
  tt _ := by simpa [selectorApparatus, zeroEq] using cl.atomTrue
  ff _ := by
    simpa [selectorApparatus, zeroEq] using
      (cl.neg _ sentZeroEq).not.mpr (Classical.not_not.mpr cl.atomTrue)

end Apparatus
end PropSnd.Hilbert
