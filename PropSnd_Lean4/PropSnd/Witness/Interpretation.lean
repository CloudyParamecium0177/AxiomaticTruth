import PropSnd.Witness.Predicate
import PropSnd.Hilbert.TermTheories

/-!
# Round 5 (N6): the object level

Paper 2, Proposition `witness-classes`; paper 3, Theorem `transfer` (first and third
assertions: the unregularized definition) and the first sentence of the Corollary.

**Object theories.** All theories are in the language `L` of the project (`ℒₒᵣ` with one
unary relation symbol `T`), over `PAL` (equality and PA; induction only for arithmetic
formulas). A witness class is given by a fixed formula `ω : Semisentence ℒₒᵣ 1`.
* `wQuantClause ω`: `Sent(∀vθ) → (T(∀vθ) ↔ ∀t (ω(t) → T(θ[t/v])))`, vacuous
  quantification included; with `atomClause`, `negClause`, `conjClause` it forms
  `wClauseSentence ω`.
* `CTminusW ω` [`CT⁻_W`]: `PAL`, the clauses and typing `T(e) → Sent(e)`.
* `CT0W ω` [`CT_{0,W}`]: `CTminusW ω` with the scheme `inductionRaw` (raw truth atoms).
* Presentation `¬,∧,∀` (decision D1): the `∃` clause of the papers is not an axiom; it is
  derived from the `∀` and `¬` clauses (`WClauses.truth_exQ`, model level).

**Witness class hypotheses** (`WitnessClassAx ω`): `PA ⊢ ∀t (ω(t) → t is a closed term)`
and `PA ⊢ ∀a ∃t (ω(t) ∧ val(t) = a)`, as in both papers. Instances: `ωnum` (successor
numerals) and `ωterm` (all closed terms), proved in PA (`witnessClassAx_num`,
`witnessClassAx_term`).

**Results.**
* `witness_classes` (paper 2, Proposition 5.2): `CT0W ωW ⊢ σ ↔ CT0W ωV ⊢ σ` for every
  arithmetic sentence `σ` (lifted to `L`).
* `PB ω`: the parameter-free `L`-formula `P_B(e) ≡ ∃y (h(e) = y ∧ T(y))`, `h` given by the
  fixed graph of `hTProg ω`. `substT P φ` replaces every atom `T(t)` of an `L`-formula
  by `P(t)` (negated atoms by `¬P(t)`); `models_substT` is the translation lemma.
* `transfer_interpretation` (paper 3, Theorem 1, first assertion, unregularized): every
  theorem `φ` of `CTminusW ωB` gives `CTminusW ωA ⊢ φ[P_B/T]`; in particular every axiom
  (`transfer_axioms`).
* `transfer_induction` (third assertion): `CT0W ωA ⊢ φ[P_B/T]` for every instance `φ` of
  `IΔ₀(T)`, and every theorem of `CT0W ωB` (`transfer_interpretation0`).
* `transfer_numTerm`: the two assertions above for `A, B ∈ {num, term}`.
* `corollary_numTerm` (Corollary, first sentence, without regularity): `CT0W ωnum` and
  `CT0W ωterm` have the same arithmetic consequences.
* Comparison with earlier rounds: `CTminusW ωnum`, `CT0W ωnum` prove the same sentences as
  `CTminus`, `CT0` (round 2); `CTminusW ωterm`, `CT0W ωterm` the same as `CTtermMinus`,
  `CT0term` (round 3) (`CTminusW_num_iff`, `CT0W_num_iff`, `CTminusW_term_iff`,
  `CT0W_term_iff`); hence `corollary_numTerm_old` for `CT0` and `CT0term`.

**Proof route.** Model-theoretic over `PAL` (completeness, `proveInPA`): in a model of
`CT⁻_A` the predicate defined by `P_B` is `T'(e) = Sent(e) ∧ V_{sk e}(e)` (`predOf_PB_eq`),
which satisfies `CT⁻_B` and inherits `IΔ₀` (N4, N5, `transfer_model`). Within one model the
verification of the clauses for `T'` unfolds a fixed number of truth clauses at one node; the
only induction involving `T` is the hypothesis `IΔ₀(T)`, used through the β-table transfer.

Not covered here: the regular definition `P*_B` (second assertion; node N7), the second
sentence of the Corollary (reflection, Gödel's second incompleteness theorem), and the
five-symbol presentation of paper 3 (decision D1).
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open Code

open private eqGraph conjGraph allGraph valGraph instGraph closedTermDef eval_closedTerm eval_lift
  from PropSnd.Arithmetic.Theory

/-! ### Witness classes given by formulas -/

/-- The fixed formula "`t` is a closed term code" (round 1's `closedTermDef`). -/
def closedTermF : Semisentence ℒₒᵣ 1 := closedTermDef
/-- The fixed graph of the value of a closed term (round 1's `valGraph`): `valueF(a, t)`
says `a = val(t)`. -/
def valueF : Semisentence ℒₒᵣ 2 := valGraph

/-- `∀t (ω(t) → t is a closed term)`. -/
def closedAx (ω : Semisentence ℒₒᵣ 1) : Sentence ℒₒᵣ := “∀ t, !ω t → !closedTermF t”
/-- `∀a ∃t (ω(t) ∧ val(t) = a)`. -/
def coverAx (ω : Semisentence ℒₒᵣ 1) : Sentence ℒₒᵣ := “∀ a, ∃ t, !ω t ∧ !valueF a t”

/-- PA proves that `ω` defines a class of closed terms covering every value. -/
def WitnessClassAx (ω : Semisentence ℒₒᵣ 1) : Prop := 𝗣𝗔 ⊢ closedAx ω ∧ 𝗣𝗔 ⊢ coverAx ω

/-- Successor numerals: `∃a (t = S^a 0)`. -/
def ωnum : Semisentence ℒₒᵣ 1 := “t. ∃ a, !(Program.num Program.arg).graph.val t a”
/-- All closed terms. -/
def ωterm : Semisentence ℒₒᵣ 1 := closedTermF

section models
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem eval_closedTermF (t : V) : Semiformula.Evalbm V ![t] closedTermF ↔ Code.ClosedTerm t := by
  simp [closedTermF]

@[simp] theorem eval_valueF (a t : V) : Semiformula.Evalbm V ![a, t] valueF ↔ a = value t := by
  simp [valueF, valGraph, (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff,
    value, Program.eval]

theorem models_closedAx (ω : Semisentence ℒₒᵣ 1) :
    V ⊧ₘ closedAx ω ↔ ∀ t : V, Wof ω t → Code.ClosedTerm t := by
  simp [models_iff, closedAx, Wof]

theorem models_coverAx (ω : Semisentence ℒₒᵣ 1) :
    V ⊧ₘ coverAx ω ↔ ∀ a : V, ∃ t, Wof ω t ∧ value t = a := by
  simp [models_iff, coverAx, Wof, valueF, valGraph,
    (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff, value, Program.eval, eq_comm]
  refine forall_congr' fun a => exists_congr fun t => and_congr_left fun _ => ?_
  rw [Matrix.fun_eq_vec_one (v := fun _ : Fin 1 => t)]

theorem closed_of_ax {ω : Semisentence ℒₒᵣ 1} (h : 𝗣𝗔 ⊢ closedAx ω) :
    ∀ t : V, Wof ω t → Code.ClosedTerm t :=
  (models_closedAx ω).mp (models_of_provable (inferInstanceAs (V ⊧ₘ* 𝗣𝗔)) h)

theorem witnessClass_of_ax {ω : Semisentence ℒₒᵣ 1} (h : WitnessClassAx ω) : WitnessClass (Wof (V := V) ω) :=
  ⟨closed_of_ax h.1, (models_coverAx ω).mp (models_of_provable (inferInstanceAs (V ⊧ₘ* 𝗣𝗔)) h.2)⟩

@[simp] theorem wof_num (t : V) : Wof ωnum t ↔ Wnum t := by
  simp [Wof, ωnum, Wnum, (Program.impl (V := V) (Program.num Program.arg)).spec.iff]

@[simp] theorem wof_term (t : V) : Wof ωterm t ↔ Code.ClosedTerm t := by
  simp [Wof, ωterm]

end models

/-! ### The theories `CT⁻_W` and `CT_{0,W}` -/

/-- The quantifier clause for the class defined by `ω`, vacuous quantification included. -/
def wQuantClause (ω : Semisentence ℒₒᵣ 1) : Sentence L :=
  “∀ v p f, !(lift allGraph) f v p → !(lift sentenceDef) f →
    (!tr f ↔ ∀ t g, !(lift ω) t → !(lift (ternaryApp subProg)) g v t p → !tr g)”

/-- The clauses of `CT⁻_W` without typing. -/
def wClauseSentence (ω : Semisentence ℒₒᵣ 1) : Sentence L :=
  atomClause ⋏ (negClause ⋏ (conjClause ⋏ wQuantClause ω))

/-- `CT⁻_W`. -/
def CTminusW (ω : Semisentence ℒₒᵣ 1) : Theory L := PAL + {wClauseSentence ω} + {typing}
/-- `CT_{0,W} = CT⁻_W + IΔ₀(T)`. -/
def CT0W (ω : Semisentence ℒₒᵣ 1) : Theory L := CTminusW ω + inductionRaw

theorem PAL_sub_CTminusW (ω : Semisentence ℒₒᵣ 1) : PAL ⊆ CTminusW ω :=
  Set.subset_union_left.trans Set.subset_union_left
theorem CTminusW_sub_CT0W (ω : Semisentence ℒₒᵣ 1) : CTminusW ω ⊆ CT0W ω := Set.subset_union_left
theorem PAL_sub_CT0W (ω : Semisentence ℒₒᵣ 1) : PAL ⊆ CT0W ω :=
  (PAL_sub_CTminusW ω).trans (CTminusW_sub_CT0W ω)

private theorem vec_one_const {α : Type*} (t : α) : (fun _ : Fin 1 => t) = ![t] :=
  Matrix.fun_eq_vec_one (v := fun _ : Fin 1 => t)

private theorem models_single {M : Type*} [Nonempty M] [Structure L M] {σ : Sentence L} (h : M ⊧ₘ σ) :
    M ⊧ₘ* ({σ} : Theory L) :=
  modelsTheory_iff.mpr fun hτ => by rw [Set.mem_singleton_iff.mp hτ]; exact h

section models
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

theorem models_wQuantClause (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧ wQuantClause ω ↔
      ∀ v f, Sent (allQ v f) → (T (allQ v f) ↔ ∀ t, Wof ω t → T (replace v t f)) := by
  letI expV := expanded T
  change V ⊧ₘ wQuantClause ω ↔ _
  simp [models_iff, expV, wQuantClause, allGraph, subProg, Program.allQ, Program.tag, Code.allQ, Wof,
    vec_one_const]

theorem models_atomClause_iff :
    (expanded T).toStruc ⊧ atomClause ↔
      ∀ l r : V, Code.ClosedTerm l → Code.ClosedTerm r → (T (eqn l r) ↔ value l = value r) := by
  refine ⟨read_atomClause, fun h => ?_⟩
  letI expV := expanded T
  change V ⊧ₘ atomClause
  simp [models_iff, expV, atomClause, eqGraph, valGraph,
    (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff]
  intro l r f x y hl hr hf hx hy
  subst hf hx hy
  exact h l r hl hr

theorem models_negClause_iff :
    (expanded T).toStruc ⊧ negClause ↔ ∀ f : V, Sent f → (T (Code.neg f) ↔ ¬ T f) := by
  refine ⟨read_negClause, fun h => ?_⟩
  letI expV := expanded T
  change V ⊧ₘ negClause
  simpa [models_iff, expV, negClause, (Program.impl (V := V) (Program.neg .arg)).spec.iff] using h

theorem models_conjClause_iff :
    (expanded T).toStruc ⊧ conjClause ↔
      ∀ f g : V, Sent f → Sent g → (T (Code.and f g) ↔ T f ∧ T g) := by
  refine ⟨read_conjClause, fun h => ?_⟩
  letI expV := expanded T
  change V ⊧ₘ conjClause
  simp [models_iff, expV, conjClause, conjGraph]
  intro p q f hp hq hf
  subst hf
  exact h p q hp hq

theorem models_wClauseSentence (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧ wClauseSentence ω ↔ WClauses (Wof ω) T := by
  change ((expanded T).toStruc ⊧ atomClause ∧ (expanded T).toStruc ⊧ negClause ∧
    (expanded T).toStruc ⊧ conjClause ∧ (expanded T).toStruc ⊧ wQuantClause ω) ↔ _
  rw [models_atomClause_iff, models_negClause_iff, models_conjClause_iff, models_wQuantClause]
  exact ⟨fun ⟨a, n, c, q⟩ => ⟨⟨a, n, c⟩, q⟩, fun cl => ⟨cl.atom, cl.neg, cl.and, cl.allQ⟩⟩

theorem models_PAL_expanded (T : V → Prop) : (expanded T).toStruc ⊧* PAL := by
  letI expV := expanded T
  haveI : Structure.Eq L V := ⟨fun _ _ => Iff.rfl⟩
  change V ⊧ₘ* PAL
  exact ModelsTheory.add_iff.mpr ⟨inferInstance, Theory.modelsTheory_onTheory₁.mpr (inferInstanceAs (V ⊧ₘ* 𝗣𝗔))⟩

theorem models_inductionRaw_iff : (expanded T).toStruc ⊧* inductionRaw ↔ IDelta0 T := by
  rw [idelta0_iff_models]
  letI expV := expanded T
  change V ⊧ₘ* inductionRaw ↔ _
  constructor
  · intro h k p
    exact modelsTheory_iff.mp h ⟨⟨k, p⟩, rfl⟩
  · intro h
    refine modelsTheory_iff.mpr ?_
    rintro σ ⟨⟨k, p⟩, rfl⟩
    exact h k p

/-- The models of `CT⁻_W` over a model of PA. -/
theorem models_CTminusW (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧* CTminusW ω ↔ WClauses (Wof ω) T ∧ Typing T := by
  letI expV := expanded T
  change V ⊧ₘ* CTminusW ω ↔ _
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ModelsTheory.add_iff.mp h
    obtain ⟨_, h3⟩ := ModelsTheory.add_iff.mp h1
    exact ⟨(models_wClauseSentence ω).mp (modelsTheory_iff.mp h3 (Set.mem_singleton _)),
      (models_typing T).mp (modelsTheory_iff.mp h2 (Set.mem_singleton _))⟩
  · rintro ⟨cl, typ⟩
    refine ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr ⟨models_PAL_expanded T, ?_⟩, ?_⟩
    · exact models_single (M := V) ((models_wClauseSentence ω).mpr cl)
    · exact models_single (M := V) ((models_typing T).mpr typ)

/-- The models of `CT_{0,W}` over a model of PA. -/
theorem models_CT0W (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧* CT0W ω ↔ (WClauses (Wof ω) T ∧ Typing T) ∧ IDelta0 T := by
  rw [← models_CTminusW, ← models_inductionRaw_iff]
  letI expV := expanded T
  exact ModelsTheory.add_iff

omit [V ⊧ₘ* 𝗣𝗔] in
/-- An arithmetic sentence has the same truth value in every expansion. -/
theorem models_lift (T : V → Prop) (σ : Sentence ℒₒᵣ) : (expanded T).toStruc ⊧ lift σ ↔ V ⊧ₘ σ := by
  letI expV := expanded T
  change V ⊧ₘ lift σ ↔ _
  simp only [models_iff]
  exact eval_lift T ![] σ

end models

/-! ### Paper 2, Proposition 5.2 -/

/-- Every arithmetic consequence of `CT_{0,B}` is one of `CT_{0,A}`, for a witness class `A`
and a class `B` that PA proves to consist of closed terms. -/
theorem arith_conseq {ωA ωB : Semisentence ℒₒᵣ 1} (hA : WitnessClassAx ωA) (hB : 𝗣𝗔 ⊢ closedAx ωB)
    (σ : Sentence ℒₒᵣ) (h : CT0W ωB ⊢ lift σ) : CT0W ωA ⊢ lift σ := by
  apply proveInPA (PAL_sub_CT0W ωA)
  intro W _ _ T hm
  obtain ⟨⟨cl, _⟩, ind⟩ := (models_CT0W ωA).mp hm
  obtain ⟨cl', typ', ind'⟩ := transfer_model (witnessClass_of_ax hA) cl ωB (closed_of_ax hB)
  have hm' : (expanded (Tnew T ωB)).toStruc ⊧* CT0W ωB := (models_CT0W ωB).mpr ⟨⟨cl', typ'⟩, ind' ind⟩
  have hσ : (expanded (Tnew T ωB)).toStruc ⊧ lift σ := by
    letI := expanded (Tnew T ωB)
    exact models_of_provable (M := W) hm' h
  rw [models_lift] at hσ ⊢
  exact hσ

/-- **Paper 2, Proposition 5.2 (`witness-classes`).** If PA proves that `W` and `V` consist
of closed terms and cover every number, then `CT_{0,W}` and `CT_{0,V}` have the same
arithmetic consequences. -/
theorem witness_classes {ωW ωV : Semisentence ℒₒᵣ 1} (hW : WitnessClassAx ωW) (hV : WitnessClassAx ωV)
    (σ : Sentence ℒₒᵣ) : CT0W ωW ⊢ lift σ ↔ CT0W ωV ⊢ lift σ :=
  ⟨arith_conseq hV hW.1 σ, arith_conseq hW hV.1 σ⟩

/-! ### Replacing the truth predicate by a formula -/

/-- `T(t) ↦ P(t)` at an atom. -/
def relSubst (P : Semisentence L 1) {n k : ℕ} : L.Rel k → (Fin k → Semiterm L Empty n) → Semisentence L n
  | Sum.inl r, v => .rel (Sum.inl r) v
  | Sum.inr TruthSym.truth, v => P ⇜ ![v 0]

/-- `¬T(t) ↦ ¬P(t)` at a negated atom. -/
def nrelSubst (P : Semisentence L 1) {n k : ℕ} : L.Rel k → (Fin k → Semiterm L Empty n) → Semisentence L n
  | Sum.inl r, v => .nrel (Sum.inl r) v
  | Sum.inr TruthSym.truth, v => ∼(P ⇜ ![v 0])

/-- `φ[P/T]`: every atom `T(t)` of `φ` replaced by `P(t)`. -/
def substT (P : Semisentence L 1) : {n : ℕ} → Semisentence L n → Semisentence L n
  | _, .verum => .verum
  | _, .falsum => .falsum
  | _, .rel r v => relSubst P r v
  | _, .nrel r v => nrelSubst P r v
  | _, .and φ ψ => .and (substT P φ) (substT P ψ)
  | _, .or φ ψ => .or (substT P φ) (substT P ψ)
  | _, .all φ => .all (substT P φ)
  | _, .ex φ => .ex (substT P φ)

/-- The predicate defined by `P` in `(V, X)`. -/
def predOf {V : Type*} [ORingStructure V] (X : V → Prop) (P : Semisentence L 1) (x : V) : Prop :=
  Semiformula.Eval (expanded X) ![x] Empty.elim P

section translation
variable {V : Type*} [ORingStructure V]

omit [ORingStructure V] in
/-- Term values do not depend on the truth predicate. -/
theorem val_expanded [ORingStructure V] (X Y : V → Prop) {n : ℕ} (e : Fin n → V) (t : Semiterm L Empty n) :
    Semiterm.val (expanded X) e Empty.elim t = Semiterm.val (expanded Y) e Empty.elim t := by
  induction t with
  | bvar i => rfl
  | fvar x => exact x.elim
  | func f v ih =>
    simp only [Semiterm.val_func]
    show (standardModel V).func f _ = (standardModel V).func f _
    congr 1; funext i; exact ih i

/-- **Translation lemma**: `φ[P/T]` in `(V, X)` is `φ` in `(V, P^{(V,X)})`. -/
theorem eval_substT (X : V → Prop) (P : Semisentence L 1) : ∀ {n : ℕ} (φ : Semisentence L n) (e : Fin n → V),
    Semiformula.Eval (expanded X) e Empty.elim (substT P φ) ↔
      Semiformula.Eval (expanded (predOf X P)) e Empty.elim φ := by
  intro n φ
  induction φ with
  | verum => intro e; change Semiformula.Eval _ e _ ⊤ ↔ Semiformula.Eval _ e _ ⊤; simp
  | falsum => intro e; change Semiformula.Eval _ e _ ⊥ ↔ Semiformula.Eval _ e _ ⊥; simp
  | rel r v =>
    intro e
    have hv : (fun i => Semiterm.val (expanded X) e Empty.elim (v i)) =
        (fun i => Semiterm.val (expanded (predOf X P)) e Empty.elim (v i)) :=
      funext fun i => val_expanded X _ e (v i)
    cases r with
    | inl r =>
      simp only [substT, relSubst, Semiformula.eval_rel]
      rw [hv]; exact Iff.rfl
    | inr r =>
      cases r
      simp only [substT, relSubst, Semiformula.eval_substs, Semiformula.eval_rel]
      change _ ↔ predOf X P _
      unfold predOf
      have hw : (fun i => Semiterm.val (expanded X) e Empty.elim (![v 0] i)) =
          ![(fun i => Semiterm.val (expanded (predOf X P)) e Empty.elim (v i)) 0] := by
        funext i
        cases i using Fin.cases with
        | zero => simpa using val_expanded X (predOf X P) e (v 0)
        | succ j => exact j.elim0
      rw [hw]; exact Iff.rfl
  | nrel r v =>
    intro e
    have hv : (fun i => Semiterm.val (expanded X) e Empty.elim (v i)) =
        (fun i => Semiterm.val (expanded (predOf X P)) e Empty.elim (v i)) :=
      funext fun i => val_expanded X _ e (v i)
    cases r with
    | inl r =>
      simp only [substT, nrelSubst, Semiformula.eval_nrel]
      rw [hv]; exact Iff.rfl
    | inr r =>
      cases r
      simp only [substT, nrelSubst, LogicalConnective.HomClass.map_neg, Semiformula.eval_substs,
        Semiformula.eval_nrel]
      change ¬ _ ↔ ¬ predOf X P _
      unfold predOf
      have hw : (fun i => Semiterm.val (expanded X) e Empty.elim (![v 0] i)) =
          ![(fun i => Semiterm.val (expanded (predOf X P)) e Empty.elim (v i)) 0] := by
        funext i
        cases i using Fin.cases with
        | zero => simpa using val_expanded X (predOf X P) e (v 0)
        | succ j => exact j.elim0
      rw [hw]; exact Iff.rfl
  | and φ ψ ih ih' =>
    intro e
    change Semiformula.Eval _ e _ (substT P φ ⋏ substT P ψ) ↔ Semiformula.Eval _ e _ (φ ⋏ ψ)
    simp [ih, ih']
  | or φ ψ ih ih' =>
    intro e
    change Semiformula.Eval _ e _ (substT P φ ⋎ substT P ψ) ↔ Semiformula.Eval _ e _ (φ ⋎ ψ)
    simp [ih, ih']
  | all φ ih =>
    intro e
    change Semiformula.Eval _ e _ (∀' substT P φ) ↔ Semiformula.Eval _ e _ (∀' φ)
    simp [ih]
  | ex φ ih =>
    intro e
    change Semiformula.Eval _ e _ (∃' substT P φ) ↔ Semiformula.Eval _ e _ (∃' φ)
    simp [ih]

theorem models_substT (X : V → Prop) (P : Semisentence L 1) (σ : Sentence L) :
    (expanded X).toStruc ⊧ substT P σ ↔ (expanded (predOf X P)).toStruc ⊧ σ := by
  have key := eval_substT X P σ ![]
  letI expX := expanded X
  change V ⊧ₘ substT P σ ↔ _
  simp only [models_iff]
  letI expP := expanded (predOf X P)
  exact key

end translation

/-! ### Paper 3, Theorem 1 (unregularized) -/

/-- `P_B(e) ≡ ∃y (y = h(e) ∧ T(y))`, with `h` given by the fixed graph of `hTProg ωB`.
A parameter-free `L`-formula. -/
def PB (ω : Semisentence ℒₒᵣ 1) : Semisentence L 1 := “e. ∃ y, !(lift (hTProg ω).graph.val) y e ∧ !tr y”

theorem predOf_PB {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (ω : Semisentence ℒₒᵣ 1) (X : V → Prop) (x : V) :
    predOf X (PB ω) x ↔ X (hT ω x) := by
  unfold predOf PB
  simp [(Program.impl (V := V) (hTProg ω)).spec.iff]
  rw [← eval_hTProg ω x]

section theorem1
variable {ωA ωB : Semisentence ℒₒᵣ 1} (hA : WitnessClassAx ωA) (hB : 𝗣𝗔 ⊢ closedAx ωB)
include hA hB

omit hA hB in
/-- In a model of `CT⁻_A`, `P_B` defines the predicate `T'` of N4. -/
theorem predOf_PB_eq {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop} (cl : WClauses (Wof ωA) T) :
    predOf T (PB ωB) = Tnew T ωB :=
  funext fun x => propext ((predOf_PB ωB T x).trans (Tnew_iff_hT cl ωB x).symm)

/-- **Paper 3, Theorem 1, first assertion (unregularized), as an interpretation.** For every
theorem `φ` of `CT⁻_B`, `CT⁻_A ⊢ φ[P_B/T]`. -/
theorem transfer_interpretation (φ : Sentence L) (h : CTminusW ωB ⊢ φ) : CTminusW ωA ⊢ substT (PB ωB) φ := by
  apply proveInPA (PAL_sub_CTminusW ωA)
  intro W _ _ T hm
  obtain ⟨cl, _⟩ := (models_CTminusW ωA).mp hm
  obtain ⟨cl', typ', -⟩ := transfer_model (witnessClass_of_ax hA) cl ωB (closed_of_ax hB)
  rw [models_substT, predOf_PB_eq cl]
  have hm' : (expanded (Tnew T ωB)).toStruc ⊧* CTminusW ωB := (models_CTminusW ωB).mpr ⟨cl', typ'⟩
  letI := expanded (Tnew T ωB)
  exact models_of_provable (M := W) hm' h

/-- **Paper 3, Theorem 1, first assertion (unregularized).** `CT⁻_A` proves the axioms of
`CT⁻_B` after replacement of its truth predicate by `P_B`. -/
theorem transfer_axioms : ∀ φ ∈ CTminusW ωB, CTminusW ωA ⊢ substT (PB ωB) φ :=
  fun φ hφ => transfer_interpretation hA hB φ (Entailment.by_axm _ hφ)

/-- The same interpretation for `CT_{0,B}` in `CT_{0,A}`. -/
theorem transfer_interpretation0 (φ : Sentence L) (h : CT0W ωB ⊢ φ) : CT0W ωA ⊢ substT (PB ωB) φ := by
  apply proveInPA (PAL_sub_CT0W ωA)
  intro W _ _ T hm
  obtain ⟨⟨cl, _⟩, ind⟩ := (models_CT0W ωA).mp hm
  obtain ⟨cl', typ', ind'⟩ := transfer_model (witnessClass_of_ax hA) cl ωB (closed_of_ax hB)
  rw [models_substT, predOf_PB_eq cl]
  have hm' : (expanded (Tnew T ωB)).toStruc ⊧* CT0W ωB := (models_CT0W ωB).mpr ⟨⟨cl', typ'⟩, ind' ind⟩
  letI := expanded (Tnew T ωB)
  exact models_of_provable (M := W) hm' h

/-- **Paper 3, Theorem 1, third assertion (unregularized definition).** `CT_{0,A}` proves every
instance of `IΔ₀(P_B)`. -/
theorem transfer_induction : ∀ φ ∈ inductionRaw, CT0W ωA ⊢ substT (PB ωB) φ :=
  fun φ hφ => transfer_interpretation0 hA hB φ (Entailment.by_axm _ (Or.inr hφ))

end theorem1

/-! ### The two witness classes of the papers -/

/-- PA proves that successor numerals are closed terms and name every number. -/
theorem witnessClassAx_num : WitnessClassAx ωnum := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  constructor
  · apply provable_of_models.{0}
    intro M _ _
    rw [models_closedAx]
    intro t ht
    exact witnessClass_num.closed t ((wof_num t).mp ht)
  · apply provable_of_models.{0}
    intro M _ _
    rw [models_coverAx]
    intro a
    obtain ⟨t, ht, hv⟩ := witnessClass_num.cover a
    exact ⟨t, (wof_num t).mpr ht, hv⟩

/-- PA proves that closed terms are closed terms and name every number. -/
theorem witnessClassAx_term : WitnessClassAx ωterm := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  constructor
  · apply provable_of_models.{0}
    intro M _ _
    rw [models_closedAx]
    intro t ht
    exact (wof_term t).mp ht
  · apply provable_of_models.{0}
    intro M _ _
    rw [models_coverAx]
    intro a
    obtain ⟨t, ht, hv⟩ := witnessClass_term.cover a
    exact ⟨t, (wof_term t).mpr ht, hv⟩

/-- The classes `{num, term}` of paper 3, as formulas. -/
def numTerm : Set (Semisentence ℒₒᵣ 1) := {ωnum, ωterm}

theorem witnessClassAx_of_numTerm {ω : Semisentence ℒₒᵣ 1} (h : ω ∈ numTerm) : WitnessClassAx ω := by
  rcases h with h | h
  · exact h ▸ witnessClassAx_num
  · exact h ▸ witnessClassAx_term

/-- **Paper 3, Theorem 1 (unregularized definition), for `A, B ∈ {num, term}`.** The
parameter-free formula `P_B = PB ωB` satisfies: `CT⁻_A` proves every axiom of `CT⁻_B` with `T`
replaced by `P_B`, and `CT_{0,A}` proves every instance of `IΔ₀(P_B)`. -/
theorem transfer_numTerm {ωA ωB : Semisentence ℒₒᵣ 1} (hA : ωA ∈ numTerm) (hB : ωB ∈ numTerm) :
    (∀ φ ∈ CTminusW ωB, CTminusW ωA ⊢ substT (PB ωB) φ) ∧
      (∀ φ ∈ inductionRaw, CT0W ωA ⊢ substT (PB ωB) φ) :=
  ⟨transfer_axioms (witnessClassAx_of_numTerm hA) (witnessClassAx_of_numTerm hB).1,
    transfer_induction (witnessClassAx_of_numTerm hA) (witnessClassAx_of_numTerm hB).1⟩

/-- **Paper 3, Corollary, first sentence (without regularity).** The numeral and the closed-term
versions of `CT₀` have the same arithmetic consequences. -/
theorem corollary_numTerm (σ : Sentence ℒₒᵣ) : CT0W ωnum ⊢ lift σ ↔ CT0W ωterm ⊢ lift σ :=
  witness_classes witnessClassAx_num witnessClassAx_term σ

/-! ### Comparison with the object theories of rounds 2 and 3

`CTminusW ωnum` and `CTminusW ωterm` are new axiom sets (their quantifier clause is
`wQuantClause ω`). They prove exactly the same `L`-sentences as the theories `CTminus`
(round 2, numeral clause `quantClause`) and `CTtermMinus` (round 3, closed-term clause
`termQuantClause`); likewise with `IΔ₀(T)`. The proof compares the models over `PAL`. -/

/-- Two theories over `PAL` with the same expansions of models of PA prove the same sentences. -/
theorem provable_iff_of_models {Th Th' : Theory L} (s : PAL ⊆ Th) (s' : PAL ⊆ Th')
    (h : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      (expanded T).toStruc ⊧* Th ↔ (expanded T).toStruc ⊧* Th') (φ : Sentence L) :
    Th ⊢ φ ↔ Th' ⊢ φ := by
  constructor
  · intro hφ
    apply proveInPA s'
    intro W _ _ T hm
    letI := expanded T
    exact models_of_provable (M := W) ((h W T).mpr hm) hφ
  · intro hφ
    apply proveInPA s
    intro W _ _ T hm
    letI := expanded T
    exact models_of_provable (M := W) ((h W T).mp hm) hφ

section comparison
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

theorem models_quantClause_iff :
    (expanded T).toStruc ⊧ quantClause ↔
      ∀ v f, Sent (allQ v f) → (T (allQ v f) ↔ ∀ a, T (replace v (num a) f)) := by
  letI expV := expanded T
  change V ⊧ₘ quantClause ↔ _
  simp [models_iff, expV, quantClause, allGraph, instGraph, Program.allQ, Program.tag, Code.allQ]

theorem models_CTminus_old : (expanded T).toStruc ⊧* CTminus ↔ Clauses T ∧ Typing T := by
  have hc : (expanded T).toStruc ⊧ clauseSentence ↔ Clauses T := by
    change ((expanded T).toStruc ⊧ atomClause ∧ (expanded T).toStruc ⊧ negClause ∧
      (expanded T).toStruc ⊧ conjClause ∧ (expanded T).toStruc ⊧ quantClause) ↔ _
    rw [models_atomClause_iff, models_negClause_iff, models_conjClause_iff, models_quantClause_iff]
    exact ⟨fun ⟨a, n, c, q⟩ => ⟨⟨a, n, c⟩, q⟩, fun cl => ⟨cl.atom, cl.neg, cl.and, cl.allQ⟩⟩
  letI expV := expanded T
  change V ⊧ₘ* CTminus ↔ _
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ModelsTheory.add_iff.mp h
    obtain ⟨_, h3⟩ := ModelsTheory.add_iff.mp h1
    exact ⟨hc.mp (modelsTheory_iff.mp h3 (Set.mem_singleton _)),
      (models_typing T).mp (modelsTheory_iff.mp h2 (Set.mem_singleton _))⟩
  · rintro ⟨cl, typ⟩
    refine ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr ⟨models_PAL_expanded T, ?_⟩, ?_⟩
    · exact models_single (M := V) (hc.mpr cl)
    · exact models_single (M := V) ((models_typing T).mpr typ)

theorem models_CTtermMinus_old : (expanded T).toStruc ⊧* CTtermMinus ↔ TermClauses T ∧ Typing T := by
  have hc : (expanded T).toStruc ⊧ termClauseSentence ↔ TermClauses T := by
    change ((expanded T).toStruc ⊧ atomClause ∧ (expanded T).toStruc ⊧ negClause ∧
      (expanded T).toStruc ⊧ conjClause ∧ (expanded T).toStruc ⊧ termQuantClause) ↔ _
    rw [models_atomClause_iff, models_negClause_iff, models_conjClause_iff, models_termQuantClause]
    exact ⟨fun ⟨a, n, c, q⟩ => ⟨⟨a, n, c⟩, q⟩, fun cl => ⟨cl.atom, cl.neg, cl.and, cl.allQ⟩⟩
  letI expV := expanded T
  change V ⊧ₘ* CTtermMinus ↔ _
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ModelsTheory.add_iff.mp h
    obtain ⟨_, h3⟩ := ModelsTheory.add_iff.mp h1
    exact ⟨hc.mp (modelsTheory_iff.mp h3 (Set.mem_singleton _)),
      (models_typing T).mp (modelsTheory_iff.mp h2 (Set.mem_singleton _))⟩
  · rintro ⟨cl, typ⟩
    refine ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr ⟨models_PAL_expanded T, ?_⟩, ?_⟩
    · exact models_single (M := V) (hc.mpr cl)
    · exact models_single (M := V) ((models_typing T).mpr typ)

theorem models_CTminusW_num : (expanded T).toStruc ⊧* CTminusW ωnum ↔ (expanded T).toStruc ⊧* CTminus := by
  rw [models_CTminusW, models_CTminus_old, ← wclauses_num_iff]
  have : Wof (V := V) ωnum = Wnum := funext fun t => propext (wof_num t)
  rw [this]

theorem models_CTminusW_term :
    (expanded T).toStruc ⊧* CTminusW ωterm ↔ (expanded T).toStruc ⊧* CTtermMinus := by
  rw [models_CTminusW, models_CTtermMinus_old, ← wclauses_term_iff]
  have : Wof (V := V) ωterm = Code.ClosedTerm := funext fun t => propext (wof_term t)
  rw [this]

omit [V ⊧ₘ* 𝗣𝗔] in
theorem models_add_inductionRaw {Th Th' : Theory L}
    (h : (expanded T).toStruc ⊧* Th ↔ (expanded T).toStruc ⊧* Th') :
    (expanded T).toStruc ⊧* (Th + inductionRaw) ↔ (expanded T).toStruc ⊧* (Th' + inductionRaw) := by
  letI expV := expanded T
  change V ⊧ₘ* (Th + inductionRaw) ↔ V ⊧ₘ* (Th' + inductionRaw)
  rw [ModelsTheory.add_iff, ModelsTheory.add_iff]
  exact and_congr_left' h

end comparison

private theorem PAL_sub_CTminus : PAL ⊆ CTminus := Set.subset_union_left.trans Set.subset_union_left

/-- `CT⁻_num` of this round proves the same sentences as `CTminus` of round 2. -/
theorem CTminusW_num_iff (φ : Sentence L) : CTminusW ωnum ⊢ φ ↔ CTminus ⊢ φ :=
  provable_iff_of_models (PAL_sub_CTminusW _) PAL_sub_CTminus (fun _ _ _ _ => models_CTminusW_num) φ

/-- `CT_{0,num}` of this round proves the same sentences as `CT0` of round 2. -/
theorem CT0W_num_iff (φ : Sentence L) : CT0W ωnum ⊢ φ ↔ CT0 ⊢ φ :=
  provable_iff_of_models (PAL_sub_CT0W _) (PAL_sub_CTminus.trans Set.subset_union_left)
    (fun _ _ _ _ => models_add_inductionRaw models_CTminusW_num) φ

/-- `CT⁻_term` of this round proves the same sentences as `CTtermMinus` of round 3. -/
theorem CTminusW_term_iff (φ : Sentence L) : CTminusW ωterm ⊢ φ ↔ CTtermMinus ⊢ φ :=
  provable_iff_of_models (PAL_sub_CTminusW _) PAL_sub_CTtermMinus (fun _ _ _ _ => models_CTminusW_term) φ

/-- `CT_{0,term}` of this round proves the same sentences as `CT0term` of round 3. -/
theorem CT0W_term_iff (φ : Sentence L) : CT0W ωterm ⊢ φ ↔ CT0term ⊢ φ :=
  provable_iff_of_models (PAL_sub_CT0W _) (PAL_sub_CTtermMinus.trans CTtermMinus_sub_0)
    (fun _ _ _ _ => models_add_inductionRaw models_CTminusW_term) φ

/-- **Paper 3, Corollary, first sentence (without regularity), for the theories of rounds 2
and 3.** `CT0` (numerals) and `CT0term` (closed terms) have the same arithmetic consequences. -/
theorem corollary_numTerm_old (σ : Sentence ℒₒᵣ) : CT0 ⊢ lift σ ↔ CT0term ⊢ lift σ := by
  rw [← CT0W_num_iff, ← CT0W_term_iff]
  exact corollary_numTerm σ

end PropSnd.Witness
