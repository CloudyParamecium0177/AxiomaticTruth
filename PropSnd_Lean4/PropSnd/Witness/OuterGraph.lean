import PropSnd.Witness.Functional
import PropSnd.Hilbert.ObjectBase

/-! Paper II, Lemma 3.1. The outer disjunction is given by an arbitrary fixed
first-order arithmetic graph. In particular its graph need not be Σ₁. -/

namespace PropSnd.Witness.OuterGraph
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Arithmetic.Object PropSnd.Hilbert.Object
open Code

abbrev Graph := Semisentence ℒₒᵣ 2

/-- Arithmetic graph of the output sentence given a coded assignment. -/
def compile (d : Graph) : BFormula k → Graph
  | .eqt t u => (BFormula.eqt t u).compile.graph.val
  | .less t u => (BFormula.less t u).compile.graph.val
  | .truth t => (BFormula.truth t).compile.graph.val
  | .neg p => “y e. ∃ f, !(compile d p) f e ∧ !((Program.neg .arg).graph.val) y f”
  | .conj p q => “y e. ∃ f g, !(compile d p) f e ∧ !(compile d q) g e ∧
      !(binaryApp (.conj (.fst .arg) (.snd .arg))) y f g”
  | .exLt t p => “y e. ∃ n s, !(t.compile.graph.val) n e ∧ !lenDef n s ∧
      (∀ i < n, ∀ a f, !adjoinDef a i e → !nthDef f s i → !(compile d p) f a) ∧ !d y s”

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem graph_iff {g : Graph} (hg : ProvablyFunctional g) (v : Fin 2 → V) :
    Semiformula.Evalbm V v g ↔ v 0 = fnOf g (v 1) := by
  have h : v = ![v 0, v 1] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ l => exact l.elim0
  conv_lhs => rw [h]
  exact fnOf_spec hg _ _

private theorem neg_iff (d : Graph) (p : BFormula k) (hp : ProvablyFunctional (compile d p))
    (v : Fin 2 → V) :
    Semiformula.Evalbm V v (compile d (.neg p)) ↔ v 0 = Code.neg (fnOf (compile d p) (v 1)) := by
  simp [compile, graph_iff hp, (Program.impl (V := V) (Program.neg .arg)).spec.iff]

private theorem conj_iff (d : Graph) (p q : BFormula k)
    (hp : ProvablyFunctional (compile d p)) (hq : ProvablyFunctional (compile d q))
    (v : Fin 2 → V) :
    Semiformula.Evalbm V v (compile d (.conj p q)) ↔
      v 0 = Code.and (fnOf (compile d p) (v 1)) (fnOf (compile d q) (v 1)) := by
  simp [compile, graph_iff hp, graph_iff hq]

private theorem instanceTable (g : Graph) (hg : ProvablyFunctional g) (e n : V) :
    ∃ s, len s = n ∧ ∀ i < n, nth s i = fnOf g (adjoin i e) := by
  haveI := fnOf_definable (V := V) hg
  haveI : Language.DefinableFunction₁ ℒₒᵣ (fun i : V => fnOf g (adjoin i e)) := by definability
  exact table_exists (fun i => fnOf g (adjoin i e)) n

private noncomputable def rows (g : Graph) (hg : ProvablyFunctional g) (e n : V) : V :=
  (instanceTable g hg e n).choose

private theorem rows_spec (g : Graph) (hg : ProvablyFunctional g) (e n : V) :
    len (rows g hg e n) = n ∧ ∀ i < n, nth (rows g hg e n) i = fnOf g (adjoin i e) :=
  (instanceTable g hg e n).choose_spec

private theorem ex_iff (d : Graph) (hd : ProvablyFunctional d) (t : BTerm k) (p : BFormula (k+1))
    (hp : ProvablyFunctional (compile d p)) (v : Fin 2 → V) :
    Semiformula.Evalbm V v (compile d (.exLt t p)) ↔
      v 0 = fnOf d (rows (compile d p) hp (v 1) (t.val (v 1))) := by
  simp [compile, graph_iff hp, graph_iff hd, (Program.impl (V := V) t.compile).spec.iff]
  obtain ⟨hlen, hentry⟩ := rows_spec (compile d p) hp (v 1) (t.val (v 1))
  constructor
  · rintro ⟨s, hs, h, eq⟩
    have he : s = rows (compile d p) hp (v 1) (t.val (v 1)) :=
      nth_ext' _ hs.symm hlen (fun i hi => (h i hi).trans (hentry i hi).symm)
    exact he ▸ eq
  · intro eq
    exact ⟨_, hlen.symm, hentry, eq⟩

private theorem total_of_models (g : Graph)
    (h : ∀ (M : Type) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (e : M),
      ∃ y, Semiformula.Evalbm M ![y,e] g ∧ ∀ z, Semiformula.Evalbm M ![z,e] g → z = y) :
    ProvablyFunctional g := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  exact (models_totalSentence g).mpr (h M)

/-- PA proves unique totality of the arithmetic translation for every fixed bounded formula. -/
theorem compile_total {d : Graph} (hd : ProvablyFunctional d) (p : BFormula k) :
    ProvablyFunctional (compile d p) := by
  induction p with
  | eqt t u | less t u | truth t => exact provablyFunctional_program _
  | neg p ih =>
    apply total_of_models
    intro M _ _ e
    simp only [neg_iff d p ih, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨_, rfl, fun _ => id⟩
  | conj p q ip iq =>
    apply total_of_models
    intro M _ _ e
    simp only [conj_iff d p q ip iq, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨_, rfl, fun _ => id⟩
  | exLt t p ih =>
    apply total_of_models
    intro M _ _ e
    simp only [ex_iff d hd t p ih, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨_, rfl, fun _ => id⟩

private theorem neg_value {d : Graph} (hd : ProvablyFunctional d) (p : BFormula k) (e : V) :
    fnOf (compile d (.neg p)) e = Code.neg (fnOf (compile d p) e) :=
  ((fnOf_spec (compile_total hd _) e _).mp
    ((neg_iff d p (compile_total hd p) ![_,e]).mpr rfl)).symm

private theorem conj_value {d : Graph} (hd : ProvablyFunctional d) (p q : BFormula k) (e : V) :
    fnOf (compile d (.conj p q)) e = Code.and (fnOf (compile d p) e) (fnOf (compile d q) e) :=
  ((fnOf_spec (compile_total hd _) e _).mp
    ((conj_iff d p q (compile_total hd p) (compile_total hd q) ![_,e]).mpr rfl)).symm

private theorem ex_value {d : Graph} (hd : ProvablyFunctional d) (t : BTerm k)
    (p : BFormula (k+1)) (e : V) :
    fnOf (compile d (.exLt t p)) e =
      fnOf d (rows (compile d p) (compile_total hd p) e (t.val e)) :=
  ((fnOf_spec (compile_total hd _) e _).mp
    ((ex_iff d hd t p (compile_total hd p) ![_,e]).mpr rfl)).symm

theorem legal_output {d : Graph} (hd : ProvablyFunctional d)
    (legal : ∀ s : V, SentSeq s → Sent (fnOf d s)) (p : BFormula k) (e : V) :
    Sent (fnOf (compile d p) e) := by
  induction p generalizing e with
  | eqt t u | less t u | truth t =>
    rw [compile, fnOf_program]
    exact compile_sentence _ _
  | neg p ih =>
    rw [neg_value hd]
    exact sentNeg _ (ih _)
  | conj p q ip iq =>
    rw [conj_value hd]
    exact sentAnd _ _ (ip _) (iq _)
  | exLt t p ih =>
    rw [ex_value hd]
    apply legal
    obtain ⟨hlen, h⟩ := rows_spec (compile d p) (compile_total hd p) e (t.val e)
    intro i hi
    rw [h i (hlen ▸ hi)]
    exact ih _

/-- Purely arithmetic sentencehood requirement for an outer disjunction. -/
def legality (d : Graph) : Sentence ℒₒᵣ :=
  “∀ s y, !sentenceSeqDef s → !d y s → !sentenceDef y”

private theorem read_legality {d : Graph} (hd : ProvablyFunctional d) (h : 𝗣𝗔 ⊢ legality d) :
    ∀ s : V, SentSeq s → Sent (fnOf d s) := by
  have m := models_of_provable (inferInstanceAs (V ⊧ₘ* 𝗣𝗔)) h
  simpa [models_iff, legality, graph_iff hd] using m

/-- PA verifies that every output of the translated graph is a legal sentence. -/
theorem pa_compile_sentence {d : Graph} (hd : ProvablyFunctional d) (legal : 𝗣𝗔 ⊢ legality d)
    (p : BFormula k) : 𝗣𝗔 ⊢ (“∀ e y, !(compile d p) y e → !sentenceDef y” : Sentence ℒₒᵣ) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simpa [models_iff, graph_iff (compile_total hd p)] using
    (legal_output hd (read_legality (V := M) hd legal) p)

open private bitValue from PropSnd.Hilbert.Induction

/-- Truth of the output at an arbitrary internal assignment. -/
theorem correct {d : Graph} (hd : ProvablyFunctional d)
    (legal : ∀ s : V, SentSeq s → Sent (fnOf d s)) {T : V → Prop} (cl : AtomBool T)
    (od : ∀ s : V, SentSeq s → (T (fnOf d s) ↔ ∃ i < len s, T (nth s i)))
    (p : BFormula k) (e : V) : T (fnOf (compile d p) e) ↔ p.holds T e := by
  have bad : ¬ T (Code.neg (zeroEq : V)) :=
    (cl.neg _ sentZeroEq).not.mpr (Classical.not_not.mpr cl.atomTrue)
  induction p generalizing e with
  | eqt t u =>
    rw [compile, fnOf_program, compile_eqt, bitValue]
    by_cases h : t.compile.eval e = u.compile.eval e
    · simpa [h, BFormula.holds, BTerm.val] using cl.atomTrue
    · simpa [h, BFormula.holds, BTerm.val] using bad
  | less t u =>
    rw [compile, fnOf_program, compile_less, bitValue]
    by_cases h : t.compile.eval e < u.compile.eval e
    · simpa [h, BFormula.holds, BTerm.val] using cl.atomTrue
    · simpa [h, BFormula.holds, BTerm.val] using bad
  | truth t =>
    rw [compile, fnOf_program, compile_truth]
    by_cases h : Sent (t.val e)
    · simp [BFormula.holds, Ts, BTerm.val, show Sent (t.compile.eval e) from h]
    · simpa [BFormula.holds, Ts, BTerm.val, show ¬Sent (t.compile.eval e) from h, zeroEq] using bad
  | neg p ih =>
    rw [neg_value hd, cl.neg _ (legal_output hd legal _ _)]
    exact (ih _).not
  | conj p q ip iq =>
    rw [conj_value hd, cl.and _ _ (legal_output hd legal _ _) (legal_output hd legal _ _)]
    exact and_congr (ip _) (iq _)
  | exLt t p ih =>
    rw [ex_value hd]
    obtain ⟨hlen, h⟩ := rows_spec (compile d p) (compile_total hd p) e (t.val e)
    have ls : SentSeq (rows (compile d p) (compile_total hd p) e (t.val e)) := by
      intro i hi
      rw [h i (hlen ▸ hi)]
      exact legal_output hd legal _ _
    rw [od _ ls, hlen]
    exact exists_congr (fun i => and_congr_right (fun hi => by rw [h i hi]; exact ih _))

/-- Model form, allowing an arbitrary assignment of parameters and the restricted truth atoms. -/
theorem bounded_induction {d : Graph} (hd : ProvablyFunctional d)
    (legal : ∀ s : V, SentSeq s → Sent (fnOf d s)) {T : V → Prop} (cl : AtomBool T)
    (od : ∀ s : V, SentSeq s → (T (fnOf d s) ↔ ∃ i < len s, T (nth s i)))
    (p : BFormula (k+1)) (e : V) (base : p.holds T (adjoin 0 e))
    (step : ∀ i : V, p.holds T (adjoin i e) → p.holds T (adjoin (i+1) e)) :
    ∀ i : V, p.holds T (adjoin i e) := by
  intro n
  obtain ⟨s, hs, entry⟩ := instanceTable (compile d p) (compile_total hd p) e (n+1)
  have row (i : V) (hi : i < len s) :
      Sent (nth s i) ∧ (T (nth s i) ↔ p.holds T (adjoin i e)) := by
    rw [entry i (hs ▸ hi)]
    exact ⟨legal_output hd legal _ _, correct hd legal cl od _ _⟩
  have zero : (0 : V) < len s := by simp [hs]
  have last : n < len s := by simp [hs]
  apply (row n last).2.mp
  exact sequentialInduction_graph hd legal ⟨cl.neg, cl.and⟩ od s
    (fun i hi => (row i hi).1) ((row 0 zero).2.mpr base)
    (fun i hi h => (row _ hi).2.mpr (step _ ((row i (lt_trans (by simp) hi)).2.mp h))) n last

/-- Exactness on every internal list, including the empty list. -/
def accuracy (d : Graph) : Sentence L :=
  “∀ s y, !(lift sentenceSeqDef) s → !(lift d) y s →
    (!tr y ↔ ∃ n i f, !(lift lenDef) n s ∧ i < n ∧ !(lift nthDef) f s i ∧ !tr f)”

private theorem read_accuracy {d : Graph} (hd : ProvablyFunctional d) (T : V → Prop) :
    (expanded T).toStruc ⊧ accuracy d ↔
    ∀ s : V, SentSeq s → (T (fnOf d s) ↔ ∃ i < len s, T (nth s i)) := by
  letI expV := expanded T
  change V ⊧ₘ accuracy d ↔ _
  simp [models_iff, expV, accuracy, graph_iff hd]

/-- The hypotheses of Lemma 3.1 without typing. -/
def outerTheory (d : Graph) : Theory L :=
  PAL + {atomClause ⋏ (negClause ⋏ (conjClause ⋏ accuracy d))}

private theorem read_outerTheory {d : Graph} (hd : ProvablyFunctional d) (T : V → Prop)
    (h : (expanded T).toStruc ⊧* outerTheory d) :
    AtomBool T ∧ ∀ s : V, SentSeq s → (T (fnOf d s) ↔ ∃ i < len s, T (nth s i)) := by
  letI expV := expanded T
  change V ⊧ₘ* outerTheory d at h
  obtain ⟨_, hax⟩ := ModelsTheory.add_iff.mp h
  obtain ⟨ha, hn, hc, ho⟩ : (V ⊧ₘ atomClause) ∧ (V ⊧ₘ negClause) ∧ (V ⊧ₘ conjClause) ∧
      (V ⊧ₘ accuracy d) := modelsTheory_iff.mp hax (Set.mem_singleton _)
  exact ⟨⟨read_atomClause ha, read_negClause hn, read_conjClause hc⟩, (read_accuracy hd T).mp ho⟩

/-- Object-theoretic bounded induction for the canonical sentence restriction. -/
theorem proves_restricted_induction {d : Graph} (hd : ProvablyFunctional d) (legal : 𝗣𝗔 ⊢ legality d)
    (p : BFormula (k+1)) : outerTheory d ⊢ inductionSentence p := by
  apply proveInPA Set.subset_union_left
  intro M _ _ T m
  obtain ⟨cl, od⟩ := read_outerTheory hd T m
  exact (models_inductionSentence T p).mpr fun e =>
    bounded_induction hd (read_legality hd legal) cl od p (packV e)

/-- Paper II, Lemma 3.1. The constructor has any PA-provably total arithmetic
graph sending sentence lists to sentences. The theory assumes only PA with
equality, typing, the atomic and Boolean clauses, and exactness for this graph. -/
theorem proves_bounded_induction {d : Graph} (hd : ProvablyFunctional d) (legal : 𝗣𝗔 ⊢ legality d)
    (p : BFormula (k+1)) : outerTheory d + {typing} ⊢ inductionSentenceRaw p := by
  apply proveInPA (Set.subset_union_left.trans Set.subset_union_left)
  intro M _ _ T m
  letI expM := expanded T
  change M ⊧ₘ* (outerTheory d + {typing}) at m
  obtain ⟨mb, mt⟩ := ModelsTheory.add_iff.mp m
  obtain ⟨cl, od⟩ := read_outerTheory hd T mb
  have typ := (models_typing T).mp (modelsTheory_iff.mp mt (Set.mem_singleton _))
  have agree (x : M) : Ts T x ↔ T x := ⟨And.right, fun h => ⟨typ x h, h⟩⟩
  have read (e : M) : p.holdsRaw T e ↔ p.holds T e :=
    ((holds_iff_holdsRaw T p e).trans (holdsRaw_congr agree p e)).symm
  apply (models_inductionSentenceRaw T p).mpr
  intro e base step
  simp only [read] at base step ⊢
  exact bounded_induction hd (read_legality hd legal) cl od p (packV e) base step

end PropSnd.Witness.OuterGraph
