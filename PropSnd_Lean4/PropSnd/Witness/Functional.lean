import PropSnd.Witness.Transfer
import PropSnd.Hilbert.General

/-!
# Round 5 (R5-g): functions with a PA-provably total arithmetic graph

The instruction for round 5 asks for the induction transfer to be stated for an arbitrary
function with a PA-provably total arithmetic graph, not only for `Program` terms, and for
an assessment of the same question for Lemma 3.1 of paper 2 (round 3, `Hilbert.General`,
whose apparatus consists of `Program` terms). This module supplies the bridge, in the style
of `IsProvablyFunctional` (PaperLib), on the existing Foundation base.

* `ProvablyFunctional φ`: a fixed parameter-free formula `φ(y, x)` of `ℒₒᵣ` with
  `PA ⊢ ∀x ∃y (φ(y,x) ∧ ∀z (φ(z,x) → z = y))`. Object level; no complexity bound on `φ`.
* `fnOf φ`: in a model `V` of PA, the function whose graph `φ` defines (`fnOf_spec`).
  It is definable without parameters (`fnOf_definable`), so every model-level result for
  definable functions applies to it.
* `idelta0_transfer_graph`: `IΔ₀(T) → IΔ₀(T')` whenever `T'(e) ↔ ∃y (φ(y,e) ∧ T(y))`.
  `Sent` and illegal codes are handled inside the function, as in N5; `φ` is never used as
  a bounded formula.
* `provablyFunctional_program`, `fnOf_program`: the `Program` class of rounds 1–4 is a
  special case (its graphs are `𝚺₁` formulas, total in every model of PA).
* `iterate_table`, `iterD`, `iterD_zero`, `iterD_succ`, `iterD_definable`: iteration of a
  function definable with parameters, along an internal (possibly nonstandard) number of
  steps, by PA induction for the arithmetic formula of the table. With a parameter `s` and
  the step `x ↦ concat x (g s x)` this is the recursion `r_j` of Lemma 3.1
  (`Apparatus.negPrefix`).
* Prototype for Lemma 3.1: `sequentialInductionD` (sequential induction along internal
  sentence lists from the Boolean clauses and (od), for an arbitrary outer disjunction `d`
  with a definable graph) and `sequentialInduction_graph` (for `d = fnOf φ`, `φ` provably
  functional). The rest of Lemma 3.1 (the translation `F_δ` and bounded induction) is
  not redone here; round 3's `Hilbert.General` keeps the `Program` apparatus.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open Code

/-- `∀x ∃y (φ(y,x) ∧ ∀z (φ(z,x) → z = y))`. -/
def totalSentence (φ : Semisentence ℒₒᵣ 2) : Sentence ℒₒᵣ :=
  “∀ x, ∃ y, !φ y x ∧ ∀ z, !φ z x → z = y”

/-- `φ(y, x)` is the graph of a PA-provably total function. -/
def ProvablyFunctional (φ : Semisentence ℒₒᵣ 2) : Prop := 𝗣𝗔 ⊢ totalSentence φ

section model
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

omit [V ⊧ₘ* 𝗣𝗔] in
theorem models_totalSentence (φ : Semisentence ℒₒᵣ 2) :
    V ⊧ₘ totalSentence φ ↔
      ∀ x : V, ∃ y, Semiformula.Evalbm V ![y, x] φ ∧ ∀ z, Semiformula.Evalbm V ![z, x] φ → z = y := by
  have h2 : ∀ a b : V, (fun i => Semiterm.val (standardModel V) ![a, b] Empty.elim
      (![(#0 : Semiterm ℒₒᵣ Empty 2), #1] i)) = ![a, b] := by
    intro a b; funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.cases with
      | zero => simp
      | succ k => exact k.elim0
  have h3 : ∀ a b c : V, (fun i => Semiterm.val (standardModel V) ![a, b, c] Empty.elim
      (![(#0 : Semiterm ℒₒᵣ Empty 3), #2] i)) = ![a, c] := by
    intro a b c; funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.cases with
      | zero => simp
      | succ k => exact k.elim0
  simp [models_iff, totalSentence]
  simp only [h2, h3]

open Classical in
/-- The function defined by `φ` in `V` (`0` where `φ` defines no value; never used when
`φ` is provably functional). -/
noncomputable def fnOf (φ : Semisentence ℒₒᵣ 2) (x : V) : V :=
  if h : ∃ y, Semiformula.Evalbm V ![y, x] φ then h.choose else 0

theorem fnOf_spec {φ : Semisentence ℒₒᵣ 2} (hφ : ProvablyFunctional φ) (x y : V) :
    Semiformula.Evalbm V ![y, x] φ ↔ y = fnOf φ x := by
  obtain ⟨y₀, h₀, u⟩ :=
    (models_totalSentence φ).mp (models_of_provable (inferInstanceAs (V ⊧ₘ* 𝗣𝗔)) hφ) x
  have ex : ∃ y, Semiformula.Evalbm V ![y, x] φ := ⟨y₀, h₀⟩
  have hf : fnOf φ x = y₀ := by
    unfold fnOf
    rw [dif_pos ex]
    exact u _ ex.choose_spec
  rw [hf]
  exact ⟨u y, fun e => e ▸ h₀⟩

/-- `fnOf φ` is definable, without parameters, by `φ` itself. -/
theorem fnOf_definable {φ : Semisentence ℒₒᵣ 2} (hφ : ProvablyFunctional φ) :
    Language.DefinableFunction₁ ℒₒᵣ (fnOf (V := V) φ) := by
  refine DefinedFunction.to_definable (φ := φ) ⟨fun v => ?_⟩
  have e : v = ![v 0, v 1] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ k => exact k.elim0
  rw [e]
  exact fnOf_spec hφ (v 1) (v 0)

/-- **Transfer of bounded induction along a PA-provably total arithmetic graph.** -/
theorem idelta0_transfer_graph {φ : Semisentence ℒₒᵣ 2} (hφ : ProvablyFunctional φ)
    {T T' : V → Prop} (hT : ∀ e, T' e ↔ ∃ y, Semiformula.Evalbm V ![y, e] φ ∧ T y)
    (ind : IDelta0 T) : IDelta0 T' := by
  haveI := fnOf_definable (V := V) hφ
  refine idelta0_transfer (fnOf φ) (fun e => ?_) ind
  rw [hT e]
  constructor
  · rintro ⟨y, hy, ty⟩
    exact (fnOf_spec hφ e y).mp hy ▸ ty
  · intro ty
    exact ⟨_, (fnOf_spec hφ e _).mpr rfl, ty⟩

end model

/-! ### The `Program` class is a special case -/

/-- The graph of every `Program` is PA-provably total. -/
theorem provablyFunctional_program (p : Program) : ProvablyFunctional p.graph.val := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  rw [models_totalSentence]
  intro x
  refine ⟨p.eval x, ?_, fun z hz => ?_⟩
  · simp [(Program.impl (V := M) p).spec.iff, Program.eval]
  · simpa [(Program.impl (V := M) p).spec.iff, Program.eval] using hz

theorem fnOf_program {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (p : Program) :
    fnOf (V := V) p.graph.val = p.eval := by
  funext x
  refine ((fnOf_spec (provablyFunctional_program p) x (p.eval x)).mp ?_).symm
  simp [(Program.impl (V := V) p).spec.iff, Program.eval]

/-! ### Iteration of a definable function along an internal number of steps -/

section iterate
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The table `a, f(a), …, fⁿ(a)` exists for every internal `n`. -/
theorem iterate_table (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] (a : V) :
    ∀ n : V, ∃ s, len s = n + 1 ∧ nth s 0 = a ∧ ∀ i < n, nth s (i + 1) = f (nth s i) := by
  intro n
  induction n using paInd
  · definability
  case z =>
    refine ⟨concat 0 a, by simp, ?_, fun i hi => absurd hi (by simp)⟩
    exact concat_nth_len' _ _ (by simp)
  case step n ih =>
    obtain ⟨s, hs, h0, hv⟩ := ih
    have hn : n < len s := by rw [hs]; exact lt_add_one n
    refine ⟨concat s (f (nth s n)), by simp [hs], ?_, fun i hi => ?_⟩
    · rw [concat_nth_lt _ _ (lt_of_le_of_lt (zero_le n) hn)]; exact h0
    · rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
      · have h1 : i + 1 < len s := by rw [hs]; exact add_lt_add_right hi 1
        rw [concat_nth_lt _ _ h1, concat_nth_lt _ _ (lt_trans hi hn), hv i hi]
      · rw [concat_nth_len' _ _ hs, concat_nth_lt _ _ hn]

/-- Two iteration tables agree on their common indices. -/
theorem iterate_table_unique (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] {a n n' s s' : V}
    (h0 : nth s 0 = a) (hv : ∀ i < n, nth s (i + 1) = f (nth s i))
    (h0' : nth s' 0 = a) (hv' : ∀ i < n', nth s' (i + 1) = f (nth s' i)) :
    ∀ i, i ≤ n → i ≤ n' → nth s i = nth s' i := by
  intro i
  induction i using paInd
  · definability
  case z => intro _ _; rw [h0, h0']
  case step i ih =>
    intro hi hi'
    have l : i < n := lt_of_lt_of_le (lt_add_one i) hi
    have l' : i < n' := lt_of_lt_of_le (lt_add_one i) hi'
    rw [hv i l, hv' i l', ih (le_of_lt l) (le_of_lt l')]

/-- `fⁿ(a)` for an internal `n`. -/
noncomputable def iterD (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] (a n : V) : V :=
  nth (iterate_table f a n).choose n

theorem iterD_eq_of_table (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] {a n s : V}
    (h0 : nth s 0 = a) (hv : ∀ i < n, nth s (i + 1) = f (nth s i)) {i : V} (hi : i ≤ n) :
    iterD f a i = nth s i := by
  obtain ⟨-, h0', hv'⟩ := (iterate_table f a i).choose_spec
  exact iterate_table_unique f h0' hv' h0 hv i le_rfl hi

@[simp] theorem iterD_zero (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] (a : V) :
    iterD f a 0 = a :=
  (iterate_table f a 0).choose_spec.2.1

theorem iterD_succ (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] (a n : V) :
    iterD f a (n + 1) = f (iterD f a n) := by
  obtain ⟨s, -, h0, hv⟩ := iterate_table f a (n + 1)
  rw [iterD_eq_of_table f h0 hv le_rfl, iterD_eq_of_table f h0 hv (le_of_lt (lt_add_one n))]
  exact hv n (lt_add_one n)

/-- `n ↦ fⁿ(a)` is definable (with the parameters of `f` and `a`). -/
theorem iterD_definable (f : V → V) [Language.DefinableFunction₁ ℒₒᵣ f] (a : V) :
    Language.DefinableFunction₁ ℒₒᵣ (iterD f a) := by
  have e : (fun v : Fin 2 → V => v 0 = iterD f a (v 1)) = fun v => ∃ s, len s = v 1 + 1 ∧
      nth s 0 = a ∧ (∀ i < v 1, nth s (i + 1) = f (nth s i)) ∧ v 0 = nth s (v 1) := by
    funext v
    apply propext
    constructor
    · intro h
      obtain ⟨s, hs, h0, hv⟩ := iterate_table f a (v 1)
      exact ⟨s, hs, h0, hv, h.trans (iterD_eq_of_table f h0 hv le_rfl)⟩
    · rintro ⟨s, -, h0, hv, hy⟩
      rw [hy, iterD_eq_of_table f h0 hv le_rfl]
  show Language.Definable ℒₒᵣ (fun v : Fin 2 → V => v 0 = iterD f a (v 1))
  rw [e]
  definability

/-! The recursion `r_j` of Lemma 3.1: `R(0) = ∅`, `R(j+1) = R(j) ⁀ g(R(j))`, for a function
`g` definable with parameters (in Lemma 3.1, `g(x) = ¬(u_{lh x} ∨ d(x))` with the
parameter `u`). -/

/-- The step `x ↦ x ⁀ g(x)`. -/
noncomputable def snocStep (g : V → V) (x : V) : V := concat x (g x)

instance snocStep_definable (g : V → V) [Language.DefinableFunction₁ ℒₒᵣ g] :
    Language.DefinableFunction₁ ℒₒᵣ (snocStep g) := by
  unfold snocStep; definability

/-- `R(j)`: the coded list `(g(R(h)))_{h<j}`. -/
noncomputable def recList (g : V → V) [Language.DefinableFunction₁ ℒₒᵣ g] (j : V) : V :=
  iterD (snocStep g) 0 j

theorem recList_succ (g : V → V) [Language.DefinableFunction₁ ℒₒᵣ g] (j : V) :
    recList g (j + 1) = concat (recList g j) (g (recList g j)) :=
  iterD_succ _ _ _

theorem len_recList (g : V → V) [Language.DefinableFunction₁ ℒₒᵣ g] (j : V) : len (recList g j) = j := by
  haveI := iterD_definable (snocStep g) (0 : V)
  induction j using paInd
  · unfold recList; definability
  case z => simp [recList]
  case step j ih => rw [recList_succ]; simp [ih]

theorem recList_entry (g : V → V) [Language.DefinableFunction₁ ℒₒᵣ g] :
    ∀ j h : V, h < j → nth (recList g j) h = g (recList g h) := by
  haveI := iterD_definable (snocStep g) (0 : V)
  intro j
  induction j using paInd
  · unfold recList; definability
  case z => intro h hh; exact absurd hh (by simp)
  case step j ih =>
    intro h hh
    rw [recList_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hh) with hh | rfl
    · rw [concat_nth_lt _ _ (by rw [len_recList]; exact hh)]; exact ih h hh
    · exact concat_nth_len' _ _ (len_recList g h)

end iterate

/-! ### Prototype: sequential induction of Lemma 3.1 for an arbitrary definable constructor

Round 3 (`Hilbert.General`, `Apparatus.sequentialInduction`) proves the sequential induction
of paper 2 Lemma 3.1 for an outer disjunction `d` given by a `Program`. Here `d` is an
arbitrary function with a definable graph (for instance `fnOf φ` for a provably functional
`φ`); the rows `r_j` are generated by `recList`. -/

section seqD
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

instance codeNegDef : Language.DefinableFunction₁ ℒₒᵣ (Code.neg (V := V)) := by
  unfold Code.neg; arith_def
instance codeOrDef : Language.DefinableFunction₂ ℒₒᵣ (Code.or : V → V → V) := by
  change Language.DefinableFunction₂ ℒₒᵣ (fun p q : V => Code.neg (Code.and (Code.neg p) (Code.neg q)))
  unfold Code.neg Code.and; arith_def

/-- The row step `x ↦ ¬(u_{lh x} ∨ d(x))` with the parameter `u = s`. -/
noncomputable def rowD (d : V → V) (s x : V) : V := Code.neg (Code.or (nth s (len x)) (d x))

instance rowD_definable (d : V → V) [Language.DefinableFunction₁ ℒₒᵣ d] (s : V) :
    Language.DefinableFunction₁ ℒₒᵣ (rowD d s) := by
  unfold rowD; arith_def

/-- `(¬r_h)_{h<j}`. -/
noncomputable def negPrefixD (d : V → V) [Language.DefinableFunction₁ ℒₒᵣ d] (s j : V) : V :=
  recList (rowD d s) j
/-- `r_j = u_j ∨ d((¬r_h)_{h<j})`. -/
noncomputable def auxRowD (d : V → V) [Language.DefinableFunction₁ ℒₒᵣ d] (s j : V) : V :=
  Code.or (nth s j) (d (negPrefixD d s j))

variable {d : V → V} [Language.DefinableFunction₁ ℒₒᵣ d]

theorem len_negPrefixD (s j : V) : len (negPrefixD d s j) = j := len_recList _ _

theorem negPrefixD_entry (s j h : V) (hh : h < j) :
    nth (negPrefixD d s j) h = Code.neg (auxRowD d s h) := by
  unfold negPrefixD
  rw [recList_entry _ j h hh]
  simp only [rowD, auxRowD, negPrefixD, len_recList]

theorem negPrefixD_closed (hd : ∀ s : V, SentSeq s → Sent (d s)) {s : V} (hs : SentSeq s) :
    ∀ j : V, SentSeq (negPrefixD d s j) := by
  haveI := iterD_definable (snocStep (rowD d s)) (0 : V)
  intro j
  induction j using paInd
  · unfold negPrefixD recList; arith_def
  case z => intro i hi; simp [len_negPrefixD] at hi
  case step j ih =>
    intro i hi
    rw [len_negPrefixD] at hi
    rw [negPrefixD_entry _ _ _ hi]
    exact sentNeg _ (sentOr _ _ (sentEntry hs _) (hd _ (by
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi' | rfl
      · intro k hk
        rw [len_negPrefixD] at hk
        have := ih k (by rw [len_negPrefixD]; exact lt_trans hk hi')
        rw [negPrefixD_entry _ _ _ (lt_trans hk hi')] at this
        rw [negPrefixD_entry _ _ _ hk]
        exact this
      · exact ih)))

/-- **Sequential induction for an arbitrary definable outer disjunction** (paper 2, Lemma 3.1,
first half): Boolean clauses and (od) for `d` give induction along every internal sentence
list. -/
theorem sequentialInductionD {T : V → Prop} (hd : ∀ s : V, SentSeq s → Sent (d s))
    (bc : BooleanClauses T) (od : ∀ s : V, SentSeq s → (T (d s) ↔ ∃ i < len s, T (nth s i)))
    (s : V) (hs : SentSeq s)
    (initial : T (nth s 0)) (step : ∀ i, i+1 < len s → T (nth s i) → T (nth s (i+1))) :
    ∀ j < len s, T (nth s j) := by
  intro j hj
  have positive := lt_of_le_of_lt (zero_le j) hj
  let I := {i : V // i < len s}
  let g : PropSnd.Outer.Segment I := {
    origin := ⟨0, positive⟩
    before := fun i j => i.val < j.val
    consecutive := fun i j => j.val = i.val+1
    firstOrPred := by
      intro i
      rcases zero_or_succ i.val with eq | ⟨k, eq⟩
      · exact Or.inl (Subtype.ext eq)
      · exact Or.inr ⟨⟨k, lt_trans (by simp : k<k+1) (eq ▸ i.property)⟩, eq⟩
    beforeOfNext := by intro i j e; simp [e]
    transBefore := fun hi hj => lt_trans hi hj }
  have rowSent (i : V) : Sent (auxRowD d s i) :=
    sentOr _ _ (sentEntry hs _) (hd _ (negPrefixD_closed hd hs _))
  apply PropSnd.Outer.sequentialOfTruthRecursion g (fun i => T (nth s i.val))
    (fun i => T (auxRowD d s i.val)) ?_ initial ?_ ⟨j, hj⟩
  · intro i
    change T (Code.or (nth s i.val) (d (negPrefixD d s i.val))) ↔
      T (nth s i.val) ∨ ∃ h : I, h.val < i.val ∧ ¬T (auxRowD d s h.val)
    rw [bc.disj (sentEntry hs _) (hd _ (negPrefixD_closed hd hs _)), od _ (negPrefixD_closed hd hs _)]
    apply or_congr_right
    constructor
    · rintro ⟨h, lt, good⟩
      have hi : h < i.val := by simpa [len_negPrefixD] using lt
      rw [negPrefixD_entry _ _ _ hi] at good
      exact ⟨⟨h, hi.trans i.property⟩, hi, (bc.neg _ (rowSent h)).mp good⟩
    · rintro ⟨h, lt, bad⟩
      have hi : h.val < i.val := lt
      refine ⟨h.val, by simpa [len_negPrefixD] using hi, ?_⟩
      rw [negPrefixD_entry _ _ _ hi]
      exact (bc.neg _ (rowSent _)).mpr bad
  · intro i k eq good
    change k.val = i.val+1 at eq
    rw [eq]; exact step _ (eq ▸ k.property) good

end seqD

/-- The same for the function of a PA-provably total graph `φ`. -/
theorem sequentialInduction_graph {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    {φ : Semisentence ℒₒᵣ 2} (hφ : ProvablyFunctional φ) {T : V → Prop}
    (hd : ∀ s : V, SentSeq s → Sent (fnOf φ s)) (bc : BooleanClauses T)
    (od : ∀ s : V, SentSeq s → (T (fnOf φ s) ↔ ∃ i < len s, T (nth s i)))
    (s : V) (hs : SentSeq s)
    (initial : T (nth s 0)) (step : ∀ i, i+1 < len s → T (nth s i) → T (nth s (i+1))) :
    ∀ j < len s, T (nth s j) :=
  haveI := fnOf_definable (V := V) hφ
  sequentialInductionD hd bc od s hs initial step

end PropSnd.Witness
