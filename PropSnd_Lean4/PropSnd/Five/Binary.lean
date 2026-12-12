import PropSnd.Witness.SatInterp

/-!
# Round 7 (R7-d): the language with a binary satisfaction symbol

Paper 3 states `CS⁻` with a binary relation symbol `D(φ, α)`. Round 6 wrote `CS⁻` in the
project's language `L` (`ℒₒᵣ` with one unary symbol), reading `D(φ, α)` as `T(⟪φ, α⟫)`
(decision N8-1). This file adds the language of the paper and the definitional interchange
with the round-6 reading.

* `L2`: `ℒₒᵣ` with one binary relation symbol `D` (`dr`); `expanded2 D` the expansion of a
  model of PA by a binary predicate; `PAL2`: equality and PA in `L2` (no axiom on `D`,
  induction only for arithmetic formulas); `proveInPA2`: completeness for theories over
  `PAL2` (the same proof as round 3's `proveInPA`).
* Translations. `substD P φ` (`L2 → L`): every atom `D(s, t)` of `φ` replaced by `P(s, t)`
  for an `L`-formula `P` with two free variables; `substS Q φ` (`L → L2`): every atom
  `T(t)` replaced by `Q(t)` for an `L2`-formula `Q` with one free variable. Arithmetic atoms
  and the logical structure are unchanged; terms are copied (`tmL`, `tmL2`). Translation
  lemmas `eval_substD`, `eval_substS`, `models_substD`, `models_substS`; arithmetic is fixed:
  `substD_lift2 : (lift2 σ)[P/D] = lift σ`, `substS_lift : (lift σ)[Q/T] = lift2 σ`.
  `substDD P φ` (`L2 → L2`) replaces `D(s, t)` by an `L2`-formula `P(s, t)`
  (`eval_substDD`, `models_substDD`, `substDD_lift2`); it is used for the change of
  presentation of the satisfaction predicate (`Five.SatObject`).
* The two parameter-free definitions of the task: `DofS`: `D(x, y) :≡ S(⟨x, y⟩)` (an
  `L`-formula, `S` the unary symbol) and `SofD`: `S(z) :≡ D(π₁ z, π₂ z)` (an `L2`-formula),
  with PA's pairing `⟪·,·⟫` and projections `π₁, π₂`. They are mutually inverse:
  `relOf_DofS_SofD`, `predOf2_SofD_DofS` (model level, from `pi₁_pair`, `pi₂_pair`,
  `pair_unpair`) and, as theorems of `PAL` and `PAL2`, `roundtrip_S`, `roundtrip_D`.
  This is a definitional equivalence (not only a pair of interpretations): composing the two
  definitions gives back the original predicate, provably.
* `CSminus2`: `CS⁻` (presentation `¬, ∧, ∀`) written natively in `L2`, the clauses stated
  with `D(φ, α)`; `models_CSminus2`: its models over a model of PA are exactly the binary
  predicates with `CSClauses D`.
* Derivability transfer: `CSminus2_to_CSminus` (`CSminus2 ⊢ φ ⇒ CSminus ⊢ φ[DofS/D]`) and
  `CSminus_to_CSminus2` (`CSminus ⊢ ψ ⇒ CSminus2 ⊢ ψ[SofD/T]`).
-/

namespace PropSnd.Five
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open Code

open private eqGraph conjGraph allGraph from PropSnd.Arithmetic.Theory
open private models_single from PropSnd.Witness.Interpretation

/-! ### The language `L2` -/

/-- The binary satisfaction symbol. -/
inductive SatSym : ℕ → Type where
  | sat : SatSym 2

/-- `ℒₒᵣ` with one binary relation symbol `D`. -/
def L2 : Language := ⟨Language.ORing.Func, fun k => Language.ORing.Rel k ⊕ SatSym k⟩

instance : L2.ORing where
  eq := Sum.inl Language.ORing.Rel.eq
  lt := Sum.inl Language.ORing.Rel.lt
  zero := Language.ORing.Func.zero
  one := Language.ORing.Func.one
  add := Language.ORing.Func.add
  mul := Language.ORing.Func.mul

def incl2 : ℒₒᵣ →ᵥ L2 := ⟨id, Sum.inl⟩
/-- Arithmetic formulas as `L2`-formulas. -/
def lift2 {k : ℕ} (φ : Semisentence ℒₒᵣ k) : Semisentence L2 k := φ.lMap incl2
/-- The atom `D(#0, #1)`. -/
def dr : Semisentence L2 2 := .rel (.inr .sat) ![#0, #1]

/-- A model of arithmetic expanded by a binary predicate. -/
def expanded2 {V : Type*} [ORingStructure V] (D : V → V → Prop) : Structure L2 V where
  func := (standardModel V).func
  rel := fun _ r v => match r with
    | .inl r => (standardModel V).rel r v
    | .inr .sat => D (v 0) (v 1)

/-- Equality and PA in the language `L2`. -/
def PAL2 : Theory L2 := 𝗘𝗤 + ((𝗣𝗔 : Theory ℒₒᵣ).lMap incl2)

section eval
variable {V : Type*} [ORingStructure V]

@[simp] theorem eval_lift2 (D : V → V → Prop) {k : ℕ} (v : Fin k → V) (φ : Semisentence ℒₒᵣ k) :
    Semiformula.Eval (expanded2 D) v Empty.elim (lift2 φ) ↔ Semiformula.Evalbm V v φ :=
  Semiformula.eval_lMap (Φ := incl2) (s₂ := expanded2 D)

@[simp] theorem eval_dr (D : V → V → Prop) (v : Fin 2 → V) :
    Semiformula.Eval (expanded2 D) v Empty.elim dr ↔ D (v 0) (v 1) := Iff.rfl

instance eq_expanded2 (D : V → V → Prop) : @Structure.Eq L2 V (expanded2 D) _ :=
  letI := expanded2 D
  ⟨fun _ _ => Iff.rfl⟩

end eval

/-- In a normal model of `L2` the arithmetic symbols have the induced interpretation and the
extra relation is binary. -/
private theorem presentation2 {W : Type*} [ORingStructure W] [m : Structure L2 W] [Structure.ORing L2 W] :
    ∃ D : W → W → Prop, m = expanded2 D := by
  let D : W → W → Prop := fun x y => m.rel (Sum.inr SatSym.sat) ![x, y]
  refine ⟨D, Structure.ext ?_ ?_⟩
  · apply funext₃; intro k f v
    match k, f with
    | _, Language.ORing.Func.zero =>
      rw [Matrix.empty_eq v]; exact Structure.zero_eq_of_lang (L := L2) (M := W)
    | _, Language.ORing.Func.one =>
      rw [Matrix.empty_eq v]; exact Structure.one_eq_of_lang (L := L2) (M := W)
    | _, Language.ORing.Func.add => exact Structure.add_eq_of_lang (L := L2) (v := v)
    | _, Language.ORing.Func.mul => exact Structure.mul_eq_of_lang (L := L2) (v := v)
  · apply funext₃; intro k r v
    match k, r with
    | _, .inl Language.ORing.Rel.eq => exact propext (Structure.eq_lang (L := L2) (v := v))
    | _, .inl Language.ORing.Rel.lt => exact propext (Structure.lt_lang (L := L2) (v := v))
    | _, .inr SatSym.sat =>
      change m.rel _ v = m.rel _ ![v 0, v 1]
      congr 1; funext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl

/-- Completeness for every `L2`-theory containing `PAL2`. -/
theorem proveInPA2 {Th : Theory L2} (sub : PAL2 ⊆ Th) (σ : Sentence L2)
    (result : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (D : W → W → Prop),
      (expanded2 D).toStruc ⊧* Th → (expanded2 D).toStruc ⊧ σ) : Th ⊢ σ := by
  haveI : 𝗘𝗤 ⪯ Th := Entailment.WeakerThan.ofSubset (by
    intro x hx; exact sub (Or.inl hx))
  apply complete
  apply consequence_iff_consequence.{_,0}.mp
  apply consequence_iff_eq.mpr
  intro M ne m eq hTh
  let W := Structure.Model L2 M
  have mw : W ⊧ₘ* Th := Structure.ElementaryEquiv.modelsTheory.mp hTh
  apply (Structure.ElementaryEquiv.models (M₁ := M) (M₂ := W)).mpr
  obtain ⟨D, e⟩ := presentation2 (W := W)
  change (inferInstance : Structure L2 W).toStruc ⊧ σ
  change ((inferInstance : Structure L2 W).toStruc ⊧* Th) at mw
  rw [e] at mw ⊢
  letI expW := expanded2 D
  change W ⊧ₘ* Th at mw
  have mc : W ⊧ₘ* PAL2 := ModelsTheory.of_ss mw sub
  obtain ⟨_, pa⟩ := ModelsTheory.add_iff.mp mc
  haveI : W ⊧ₘ* 𝗣𝗔 := Theory.modelsTheory_onTheory₁.mp pa
  exact result W D mw

theorem models_PAL2_expanded {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (D : V → V → Prop) :
    (expanded2 D).toStruc ⊧* PAL2 := by
  letI expV := expanded2 D
  haveI : Structure.Eq L2 V := ⟨fun _ _ => Iff.rfl⟩
  change V ⊧ₘ* PAL2
  exact ModelsTheory.add_iff.mpr ⟨inferInstance, Theory.modelsTheory_onTheory₁.mpr (inferInstanceAs (V ⊧ₘ* 𝗣𝗔))⟩

/-! ### Terms -/

/-- `L2`-terms as `L`-terms (the function symbols are those of `ℒₒᵣ` in both). -/
def tmL {n : ℕ} : Semiterm L2 Empty n → Semiterm L Empty n
  | #x => #x
  | &x => x.elim
  | .func f v => .func f (fun i => tmL (v i))

/-- `L`-terms as `L2`-terms. -/
def tmL2 {n : ℕ} : Semiterm L Empty n → Semiterm L2 Empty n
  | #x => #x
  | &x => x.elim
  | .func f v => .func f (fun i => tmL2 (v i))

section terms
variable {V : Type*} [ORingStructure V]

theorem val_tmL (X : V → Prop) (D : V → V → Prop) {n : ℕ} (e : Fin n → V) (t : Semiterm L2 Empty n) :
    Semiterm.val (expanded X) e Empty.elim (tmL t) = Semiterm.val (expanded2 D) e Empty.elim t := by
  induction t with
  | bvar i => rfl
  | fvar x => exact x.elim
  | func f v ih =>
    simp only [tmL, Semiterm.val_func]
    show (standardModel V).func f _ = (standardModel V).func f _
    congr 1; funext i; exact ih i

theorem val_tmL2 (X : V → Prop) (D : V → V → Prop) {n : ℕ} (e : Fin n → V) (t : Semiterm L Empty n) :
    Semiterm.val (expanded2 D) e Empty.elim (tmL2 t) = Semiterm.val (expanded X) e Empty.elim t := by
  induction t with
  | bvar i => rfl
  | fvar x => exact x.elim
  | func f v ih =>
    simp only [tmL2, Semiterm.val_func]
    show (standardModel V).func f _ = (standardModel V).func f _
    congr 1; funext i; exact ih i

end terms

theorem tmL_lMap {n : ℕ} : ∀ t : Semiterm ℒₒᵣ Empty n, tmL (t.lMap incl2) = t.lMap incl
  | #x => rfl
  | &x => x.elim
  | .func f v => by
    simp only [Semiterm.lMap_func, tmL]
    exact congrArg _ (funext fun i => tmL_lMap (v i))

theorem tmL2_lMap {n : ℕ} : ∀ t : Semiterm ℒₒᵣ Empty n, tmL2 (t.lMap incl) = t.lMap incl2
  | #x => rfl
  | &x => x.elim
  | .func f v => by
    simp only [Semiterm.lMap_func, tmL2]
    exact congrArg _ (funext fun i => tmL2_lMap (v i))

/-! ### Replacing `D` by an `L`-formula -/

/-- `D(s, t) ↦ P(s, t)` at an atom. -/
def relD (P : Semisentence L 2) {n k : ℕ} : L2.Rel k → (Fin k → Semiterm L2 Empty n) → Semisentence L n
  | Sum.inl r, v => .rel (Sum.inl r) (fun i => tmL (v i))
  | Sum.inr SatSym.sat, v => P ⇜ ![tmL (v 0), tmL (v 1)]

/-- `¬D(s, t) ↦ ¬P(s, t)` at a negated atom. -/
def nrelD (P : Semisentence L 2) {n k : ℕ} : L2.Rel k → (Fin k → Semiterm L2 Empty n) → Semisentence L n
  | Sum.inl r, v => .nrel (Sum.inl r) (fun i => tmL (v i))
  | Sum.inr SatSym.sat, v => ∼(P ⇜ ![tmL (v 0), tmL (v 1)])

/-- `φ[P/D]`: the `L`-formula obtained from the `L2`-formula `φ` by replacing every atom
`D(s, t)` by `P(s, t)`. -/
def substD (P : Semisentence L 2) : {n : ℕ} → Semisentence L2 n → Semisentence L n
  | _, .verum => .verum
  | _, .falsum => .falsum
  | _, .rel r v => relD P r v
  | _, .nrel r v => nrelD P r v
  | _, .and φ ψ => .and (substD P φ) (substD P ψ)
  | _, .or φ ψ => .or (substD P φ) (substD P ψ)
  | _, .all φ => .all (substD P φ)
  | _, .ex φ => .ex (substD P φ)

/-! ### Replacing `T` by an `L2`-formula -/

/-- `T(t) ↦ Q(t)` at an atom. -/
def relS (Q : Semisentence L2 1) {n k : ℕ} : L.Rel k → (Fin k → Semiterm L Empty n) → Semisentence L2 n
  | Sum.inl r, v => .rel (Sum.inl r) (fun i => tmL2 (v i))
  | Sum.inr TruthSym.truth, v => Q ⇜ ![tmL2 (v 0)]

/-- `¬T(t) ↦ ¬Q(t)` at a negated atom. -/
def nrelS (Q : Semisentence L2 1) {n k : ℕ} : L.Rel k → (Fin k → Semiterm L Empty n) → Semisentence L2 n
  | Sum.inl r, v => .nrel (Sum.inl r) (fun i => tmL2 (v i))
  | Sum.inr TruthSym.truth, v => ∼(Q ⇜ ![tmL2 (v 0)])

/-- `φ[Q/T]`: the `L2`-formula obtained from the `L`-formula `φ` by replacing every atom
`T(t)` by `Q(t)`. -/
def substS (Q : Semisentence L2 1) : {n : ℕ} → Semisentence L n → Semisentence L2 n
  | _, .verum => .verum
  | _, .falsum => .falsum
  | _, .rel r v => relS Q r v
  | _, .nrel r v => nrelS Q r v
  | _, .and φ ψ => .and (substS Q φ) (substS Q ψ)
  | _, .or φ ψ => .or (substS Q φ) (substS Q ψ)
  | _, .all φ => .all (substS Q φ)
  | _, .ex φ => .ex (substS Q φ)

/-- The binary relation defined by `P` in `(V, X)`. -/
def relOf {V : Type*} [ORingStructure V] (X : V → Prop) (P : Semisentence L 2) (x y : V) : Prop :=
  Semiformula.Eval (expanded X) ![x, y] Empty.elim P

/-- The predicate defined by `Q` in `(V, D)`. -/
def predOf2 {V : Type*} [ORingStructure V] (D : V → V → Prop) (Q : Semisentence L2 1) (x : V) : Prop :=
  Semiformula.Eval (expanded2 D) ![x] Empty.elim Q

section translation
variable {V : Type*} [ORingStructure V]

/-- **Translation lemma, `L2 → L`**: `φ[P/D]` in `(V, X)` is `φ` in `(V, P^{(V,X)})`. -/
theorem eval_substD (X : V → Prop) (P : Semisentence L 2) : ∀ {n : ℕ} (φ : Semisentence L2 n) (e : Fin n → V),
    Semiformula.Eval (expanded X) e Empty.elim (substD P φ) ↔
      Semiformula.Eval (expanded2 (relOf X P)) e Empty.elim φ := by
  intro n φ
  induction φ with
  | verum => intro e; change Semiformula.Eval _ e _ ⊤ ↔ Semiformula.Eval _ e _ ⊤; simp
  | falsum => intro e; change Semiformula.Eval _ e _ ⊥ ↔ Semiformula.Eval _ e _ ⊥; simp
  | rel r v =>
    intro e
    have hv : (fun i => Semiterm.val (expanded X) e Empty.elim (tmL (v i))) =
        (fun i => Semiterm.val (expanded2 (relOf X P)) e Empty.elim (v i)) :=
      funext fun i => val_tmL X _ e (v i)
    cases r with
    | inl r =>
      simp only [substD, relD, Semiformula.eval_rel]
      rw [hv]; exact Iff.rfl
    | inr r =>
      cases r
      simp only [substD, relD, Semiformula.eval_substs]
      change _ ↔ relOf X P _ _
      unfold relOf
      have hw : (fun i => Semiterm.val (expanded X) e Empty.elim (![tmL (v 0), tmL (v 1)] i)) =
          ![Semiterm.val (expanded2 (relOf X P)) e Empty.elim (v 0),
            Semiterm.val (expanded2 (relOf X P)) e Empty.elim (v 1)] := by
        funext i
        match i with
        | ⟨0, _⟩ => exact val_tmL X _ e (v 0)
        | ⟨1, _⟩ => exact val_tmL X _ e (v 1)
      rw [hw]; exact Iff.rfl
  | nrel r v =>
    intro e
    have hv : (fun i => Semiterm.val (expanded X) e Empty.elim (tmL (v i))) =
        (fun i => Semiterm.val (expanded2 (relOf X P)) e Empty.elim (v i)) :=
      funext fun i => val_tmL X _ e (v i)
    cases r with
    | inl r =>
      simp only [substD, nrelD, Semiformula.eval_nrel]
      rw [hv]; exact Iff.rfl
    | inr r =>
      cases r
      simp only [substD, nrelD, LogicalConnective.HomClass.map_neg, Semiformula.eval_substs]
      change ¬ _ ↔ ¬ relOf X P _ _
      unfold relOf
      have hw : (fun i => Semiterm.val (expanded X) e Empty.elim (![tmL (v 0), tmL (v 1)] i)) =
          ![Semiterm.val (expanded2 (relOf X P)) e Empty.elim (v 0),
            Semiterm.val (expanded2 (relOf X P)) e Empty.elim (v 1)] := by
        funext i
        match i with
        | ⟨0, _⟩ => exact val_tmL X _ e (v 0)
        | ⟨1, _⟩ => exact val_tmL X _ e (v 1)
      rw [hw]; exact Iff.rfl
  | and φ ψ ih ih' =>
    intro e
    change Semiformula.Eval _ e _ (substD P φ ⋏ substD P ψ) ↔ Semiformula.Eval _ e _ (φ ⋏ ψ)
    simp [ih, ih']
  | or φ ψ ih ih' =>
    intro e
    change Semiformula.Eval _ e _ (substD P φ ⋎ substD P ψ) ↔ Semiformula.Eval _ e _ (φ ⋎ ψ)
    simp [ih, ih']
  | all φ ih =>
    intro e
    change Semiformula.Eval _ e _ (∀' substD P φ) ↔ Semiformula.Eval _ e _ (∀' φ)
    simp [ih]
  | ex φ ih =>
    intro e
    change Semiformula.Eval _ e _ (∃' substD P φ) ↔ Semiformula.Eval _ e _ (∃' φ)
    simp [ih]

/-- **Translation lemma, `L → L2`**: `φ[Q/T]` in `(V, D)` is `φ` in `(V, Q^{(V,D)})`. -/
theorem eval_substS (D : V → V → Prop) (Q : Semisentence L2 1) : ∀ {n : ℕ} (φ : Semisentence L n) (e : Fin n → V),
    Semiformula.Eval (expanded2 D) e Empty.elim (substS Q φ) ↔
      Semiformula.Eval (expanded (predOf2 D Q)) e Empty.elim φ := by
  intro n φ
  induction φ with
  | verum => intro e; change Semiformula.Eval _ e _ ⊤ ↔ Semiformula.Eval _ e _ ⊤; simp
  | falsum => intro e; change Semiformula.Eval _ e _ ⊥ ↔ Semiformula.Eval _ e _ ⊥; simp
  | rel r v =>
    intro e
    have hv : (fun i => Semiterm.val (expanded2 D) e Empty.elim (tmL2 (v i))) =
        (fun i => Semiterm.val (expanded (predOf2 D Q)) e Empty.elim (v i)) :=
      funext fun i => val_tmL2 _ D e (v i)
    cases r with
    | inl r =>
      simp only [substS, relS, Semiformula.eval_rel]
      rw [hv]; exact Iff.rfl
    | inr r =>
      cases r
      simp only [substS, relS, Semiformula.eval_substs]
      change _ ↔ predOf2 D Q _
      unfold predOf2
      have hw : (fun i => Semiterm.val (expanded2 D) e Empty.elim (![tmL2 (v 0)] i)) =
          ![Semiterm.val (expanded (predOf2 D Q)) e Empty.elim (v 0)] := by
        funext i
        match i with
        | ⟨0, _⟩ => exact val_tmL2 _ D e (v 0)
      rw [hw]; exact Iff.rfl
  | nrel r v =>
    intro e
    have hv : (fun i => Semiterm.val (expanded2 D) e Empty.elim (tmL2 (v i))) =
        (fun i => Semiterm.val (expanded (predOf2 D Q)) e Empty.elim (v i)) :=
      funext fun i => val_tmL2 _ D e (v i)
    cases r with
    | inl r =>
      simp only [substS, nrelS, Semiformula.eval_nrel]
      rw [hv]; exact Iff.rfl
    | inr r =>
      cases r
      simp only [substS, nrelS, LogicalConnective.HomClass.map_neg, Semiformula.eval_substs]
      change ¬ _ ↔ ¬ predOf2 D Q _
      unfold predOf2
      have hw : (fun i => Semiterm.val (expanded2 D) e Empty.elim (![tmL2 (v 0)] i)) =
          ![Semiterm.val (expanded (predOf2 D Q)) e Empty.elim (v 0)] := by
        funext i
        match i with
        | ⟨0, _⟩ => exact val_tmL2 _ D e (v 0)
      rw [hw]; exact Iff.rfl
  | and φ ψ ih ih' =>
    intro e
    change Semiformula.Eval _ e _ (substS Q φ ⋏ substS Q ψ) ↔ Semiformula.Eval _ e _ (φ ⋏ ψ)
    simp [ih, ih']
  | or φ ψ ih ih' =>
    intro e
    change Semiformula.Eval _ e _ (substS Q φ ⋎ substS Q ψ) ↔ Semiformula.Eval _ e _ (φ ⋎ ψ)
    simp [ih, ih']
  | all φ ih =>
    intro e
    change Semiformula.Eval _ e _ (∀' substS Q φ) ↔ Semiformula.Eval _ e _ (∀' φ)
    simp [ih]
  | ex φ ih =>
    intro e
    change Semiformula.Eval _ e _ (∃' substS Q φ) ↔ Semiformula.Eval _ e _ (∃' φ)
    simp [ih]

theorem models_substD (X : V → Prop) (P : Semisentence L 2) (σ : Sentence L2) :
    (expanded X).toStruc ⊧ substD P σ ↔ (expanded2 (relOf X P)).toStruc ⊧ σ := by
  have key := eval_substD X P σ ![]
  letI expX := expanded X
  change V ⊧ₘ substD P σ ↔ _
  simp only [models_iff]
  letI expP := expanded2 (relOf X P)
  exact key

theorem models_substS (D : V → V → Prop) (Q : Semisentence L2 1) (σ : Sentence L) :
    (expanded2 D).toStruc ⊧ substS Q σ ↔ (expanded (predOf2 D Q)).toStruc ⊧ σ := by
  have key := eval_substS D Q σ ![]
  letI expD := expanded2 D
  change V ⊧ₘ substS Q σ ↔ _
  simp only [models_iff]
  letI expQ := expanded (predOf2 D Q)
  exact key

end translation

/-- The translations fix arithmetic: `(lift2 σ)[P/D] = lift σ`. -/
theorem substD_lift2 (P : Semisentence L 2) : ∀ {n : ℕ} (σ : Semisentence ℒₒᵣ n), substD P (lift2 σ) = lift σ := by
  intro n σ
  induction σ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    change Semiformula.rel (Sum.inl r) (fun i => tmL ((v i).lMap incl2)) = Semiformula.rel (Sum.inl r) _
    exact congrArg _ (funext fun i => tmL_lMap (v i))
  | nrel r v =>
    change Semiformula.nrel (Sum.inl r) (fun i => tmL ((v i).lMap incl2)) = Semiformula.nrel (Sum.inl r) _
    exact congrArg _ (funext fun i => tmL_lMap (v i))
  | and φ ψ ih ih' => exact congrArg₂ Semiformula.and ih ih'
  | or φ ψ ih ih' => exact congrArg₂ Semiformula.or ih ih'
  | all φ ih => exact congrArg Semiformula.all ih
  | ex φ ih => exact congrArg Semiformula.ex ih

/-- The translations fix arithmetic: `(lift σ)[Q/T] = lift2 σ`. -/
theorem substS_lift (Q : Semisentence L2 1) : ∀ {n : ℕ} (σ : Semisentence ℒₒᵣ n), substS Q (lift σ) = lift2 σ := by
  intro n σ
  induction σ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    change Semiformula.rel (Sum.inl r) (fun i => tmL2 ((v i).lMap incl)) = Semiformula.rel (Sum.inl r) _
    exact congrArg _ (funext fun i => tmL2_lMap (v i))
  | nrel r v =>
    change Semiformula.nrel (Sum.inl r) (fun i => tmL2 ((v i).lMap incl)) = Semiformula.nrel (Sum.inl r) _
    exact congrArg _ (funext fun i => tmL2_lMap (v i))
  | and φ ψ ih ih' => exact congrArg₂ Semiformula.and ih ih'
  | or φ ψ ih ih' => exact congrArg₂ Semiformula.or ih ih'
  | all φ ih => exact congrArg Semiformula.all ih
  | ex φ ih => exact congrArg Semiformula.ex ih

/-! ### Replacing `D` by an `L2`-formula (within `L2`) -/

/-- `D(s, t) ↦ P(s, t)` at an atom, `P` an `L2`-formula. -/
def relDD (P : Semisentence L2 2) {n k : ℕ} : L2.Rel k → (Fin k → Semiterm L2 Empty n) → Semisentence L2 n
  | Sum.inl r, v => .rel (Sum.inl r) v
  | Sum.inr SatSym.sat, v => P ⇜ ![v 0, v 1]

/-- `¬D(s, t) ↦ ¬P(s, t)` at a negated atom. -/
def nrelDD (P : Semisentence L2 2) {n k : ℕ} : L2.Rel k → (Fin k → Semiterm L2 Empty n) → Semisentence L2 n
  | Sum.inl r, v => .nrel (Sum.inl r) v
  | Sum.inr SatSym.sat, v => ∼(P ⇜ ![v 0, v 1])

/-- `φ[P/D]` for an `L2`-formula `P` with two free variables. -/
def substDD (P : Semisentence L2 2) : {n : ℕ} → Semisentence L2 n → Semisentence L2 n
  | _, .verum => .verum
  | _, .falsum => .falsum
  | _, .rel r v => relDD P r v
  | _, .nrel r v => nrelDD P r v
  | _, .and φ ψ => .and (substDD P φ) (substDD P ψ)
  | _, .or φ ψ => .or (substDD P φ) (substDD P ψ)
  | _, .all φ => .all (substDD P φ)
  | _, .ex φ => .ex (substDD P φ)

/-- The binary relation defined by `P` in `(V, D)`. -/
def relOf2 {V : Type*} [ORingStructure V] (D : V → V → Prop) (P : Semisentence L2 2) (x y : V) : Prop :=
  Semiformula.Eval (expanded2 D) ![x, y] Empty.elim P

section translation2
variable {V : Type*} [ORingStructure V]

/-- Term values do not depend on the satisfaction predicate. -/
theorem val_expanded2 (D D' : V → V → Prop) {n : ℕ} (e : Fin n → V) (t : Semiterm L2 Empty n) :
    Semiterm.val (expanded2 D) e Empty.elim t = Semiterm.val (expanded2 D') e Empty.elim t := by
  induction t with
  | bvar i => rfl
  | fvar x => exact x.elim
  | func f v ih =>
    simp only [Semiterm.val_func]
    show (standardModel V).func f _ = (standardModel V).func f _
    congr 1; funext i; exact ih i

/-- **Translation lemma, `L2 → L2`**: `φ[P/D]` in `(V, D)` is `φ` in `(V, P^{(V,D)})`. -/
theorem eval_substDD (D : V → V → Prop) (P : Semisentence L2 2) :
    ∀ {n : ℕ} (φ : Semisentence L2 n) (e : Fin n → V),
    Semiformula.Eval (expanded2 D) e Empty.elim (substDD P φ) ↔
      Semiformula.Eval (expanded2 (relOf2 D P)) e Empty.elim φ := by
  intro n φ
  induction φ with
  | verum => intro e; change Semiformula.Eval _ e _ ⊤ ↔ Semiformula.Eval _ e _ ⊤; simp
  | falsum => intro e; change Semiformula.Eval _ e _ ⊥ ↔ Semiformula.Eval _ e _ ⊥; simp
  | rel r v =>
    intro e
    have hv : (fun i => Semiterm.val (expanded2 D) e Empty.elim (v i)) =
        (fun i => Semiterm.val (expanded2 (relOf2 D P)) e Empty.elim (v i)) :=
      funext fun i => val_expanded2 D _ e (v i)
    cases r with
    | inl r =>
      simp only [substDD, relDD, Semiformula.eval_rel]
      rw [hv]; exact Iff.rfl
    | inr r =>
      cases r
      simp only [substDD, relDD, Semiformula.eval_substs]
      change _ ↔ relOf2 D P _ _
      unfold relOf2
      have hw : (fun i => Semiterm.val (expanded2 D) e Empty.elim (![v 0, v 1] i)) =
          ![Semiterm.val (expanded2 (relOf2 D P)) e Empty.elim (v 0),
            Semiterm.val (expanded2 (relOf2 D P)) e Empty.elim (v 1)] := by
        funext i
        match i with
        | ⟨0, _⟩ => exact val_expanded2 D _ e (v 0)
        | ⟨1, _⟩ => exact val_expanded2 D _ e (v 1)
      rw [hw]; exact Iff.rfl
  | nrel r v =>
    intro e
    have hv : (fun i => Semiterm.val (expanded2 D) e Empty.elim (v i)) =
        (fun i => Semiterm.val (expanded2 (relOf2 D P)) e Empty.elim (v i)) :=
      funext fun i => val_expanded2 D _ e (v i)
    cases r with
    | inl r =>
      simp only [substDD, nrelDD, Semiformula.eval_nrel]
      rw [hv]; exact Iff.rfl
    | inr r =>
      cases r
      simp only [substDD, nrelDD, LogicalConnective.HomClass.map_neg, Semiformula.eval_substs]
      change ¬ _ ↔ ¬ relOf2 D P _ _
      unfold relOf2
      have hw : (fun i => Semiterm.val (expanded2 D) e Empty.elim (![v 0, v 1] i)) =
          ![Semiterm.val (expanded2 (relOf2 D P)) e Empty.elim (v 0),
            Semiterm.val (expanded2 (relOf2 D P)) e Empty.elim (v 1)] := by
        funext i
        match i with
        | ⟨0, _⟩ => exact val_expanded2 D _ e (v 0)
        | ⟨1, _⟩ => exact val_expanded2 D _ e (v 1)
      rw [hw]; exact Iff.rfl
  | and φ ψ ih ih' =>
    intro e
    change Semiformula.Eval _ e _ (substDD P φ ⋏ substDD P ψ) ↔ Semiformula.Eval _ e _ (φ ⋏ ψ)
    simp [ih, ih']
  | or φ ψ ih ih' =>
    intro e
    change Semiformula.Eval _ e _ (substDD P φ ⋎ substDD P ψ) ↔ Semiformula.Eval _ e _ (φ ⋎ ψ)
    simp [ih, ih']
  | all φ ih =>
    intro e
    change Semiformula.Eval _ e _ (∀' substDD P φ) ↔ Semiformula.Eval _ e _ (∀' φ)
    simp [ih]
  | ex φ ih =>
    intro e
    change Semiformula.Eval _ e _ (∃' substDD P φ) ↔ Semiformula.Eval _ e _ (∃' φ)
    simp [ih]

theorem models_substDD (D : V → V → Prop) (P : Semisentence L2 2) (σ : Sentence L2) :
    (expanded2 D).toStruc ⊧ substDD P σ ↔ (expanded2 (relOf2 D P)).toStruc ⊧ σ := by
  have key := eval_substDD D P σ ![]
  letI expD := expanded2 D
  change V ⊧ₘ substDD P σ ↔ _
  simp only [models_iff]
  letI expP := expanded2 (relOf2 D P)
  exact key

end translation2

/-- `(lift2 σ)[P/D] = lift2 σ`. -/
theorem substDD_lift2 (P : Semisentence L2 2) : ∀ {n : ℕ} (σ : Semisentence ℒₒᵣ n), substDD P (lift2 σ) = lift2 σ := by
  intro n σ
  induction σ with
  | verum => rfl
  | falsum => rfl
  | rel r v => rfl
  | nrel r v => rfl
  | and φ ψ ih ih' => exact congrArg₂ Semiformula.and ih ih'
  | or φ ψ ih ih' => exact congrArg₂ Semiformula.or ih ih'
  | all φ ih => exact congrArg Semiformula.all ih
  | ex φ ih => exact congrArg Semiformula.ex ih

/-! ### The two definitions `D(x, y) ≡ S(⟨x, y⟩)` and `S(z) ≡ D(π₁ z, π₂ z)` -/

/-- `z = ⟪x, y⟫`. -/
def pairF : Semisentence ℒₒᵣ 3 := “z x y. !pairDef z x y”
/-- `x = π₁ z ∧ y = π₂ z`. -/
def unpairF : Semisentence ℒₒᵣ 3 := “x y z. !pi₁Def x z ∧ !pi₂Def y z”

/-- `D(x, y) :≡ S(⟨x, y⟩)`, a parameter-free `L`-formula (`S` is the unary symbol `T`). -/
def DofS : Semisentence L 2 := “x y. ∃ z, !(lift pairF) z x y ∧ !tr z”
/-- `S(z) :≡ D(π₁ z, π₂ z)`, a parameter-free `L2`-formula. -/
def SofD : Semisentence L2 1 := “z. ∃ x y, !(lift2 unpairF) x y z ∧ !dr x y”

section pairing
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem eval_pairF (v : Fin 3 → V) : Semiformula.Evalbm V v pairF ↔ v 0 = ⟪v 1, v 2⟫ := by
  simp [pairF]

@[simp] theorem eval_unpairF (v : Fin 3 → V) :
    Semiformula.Evalbm V v unpairF ↔ v 0 = π₁ (v 2) ∧ v 1 = π₂ (v 2) := by
  simp [unpairF]

theorem relOf_DofS (S : V → Prop) (x y : V) : relOf S DofS x y ↔ S ⟪x, y⟫ := by
  simp [relOf, DofS]

theorem predOf2_SofD (D : V → V → Prop) (z : V) : predOf2 D SofD z ↔ D (π₁ z) (π₂ z) := by
  simp [predOf2, SofD]

/-- Defining `S` from `D` and then `D` from that `S` gives back `D`. -/
theorem relOf_DofS_SofD (D : V → V → Prop) : relOf (predOf2 D SofD) DofS = D := by
  funext x y
  rw [relOf_DofS, predOf2_SofD, pi₁_pair, pi₂_pair]

/-- Defining `D` from `S` and then `S` from that `D` gives back `S`. -/
theorem predOf2_SofD_DofS (S : V → Prop) : predOf2 (relOf S DofS) SofD = S := by
  funext z
  rw [predOf2_SofD, relOf_DofS, pair_unpair]

end pairing

/-- **Round trip in `L`**: over `PAL` (no axiom on `T`), `T(z)` is equivalent to the formula
obtained by defining `D` from `T` and then `T` from that `D`. -/
theorem roundtrip_S {Th : Theory L} (sub : PAL ⊆ Th) :
    Th ⊢ “∀ z, (!(substD DofS SofD) z ↔ !tr z)” := by
  apply proveInPA sub
  intro W _ _ S _
  letI expW := expanded S
  change W ⊧ₘ _
  simp only [models_iff]
  have h : ∀ z : W, Semiformula.Eval (expanded S) ![z] Empty.elim (substD DofS SofD) ↔ S z := by
    intro z
    rw [eval_substD]
    change predOf2 (relOf S DofS) SofD z ↔ S z
    rw [predOf2_SofD_DofS]
  simp [h]

/-- **Round trip in `L2`**: over `PAL2` (no axiom on `D`), `D(x, y)` is equivalent to the
formula obtained by defining `T` from `D` and then `D` from that `T`. -/
theorem roundtrip_D {Th : Theory L2} (sub : PAL2 ⊆ Th) :
    Th ⊢ “∀ x y, (!(substS SofD DofS) x y ↔ !dr x y)” := by
  apply proveInPA2 sub
  intro W _ _ D _
  letI expW := expanded2 D
  change W ⊧ₘ _
  simp only [models_iff]
  have h : ∀ x y : W, Semiformula.Eval (expanded2 D) ![x, y] Empty.elim (substS SofD DofS) ↔ D x y := by
    intro x y
    rw [eval_substS]
    change relOf (predOf2 D SofD) DofS x y ↔ D x y
    rw [relOf_DofS_SofD]
  simpa [h]

/-! ### `CS⁻` in `L2` (presentation `¬, ∧, ∀`) -/

section programs
open Program

/-- `⟪⟪φ, α⟫, ψ⟫ ↦ (env φ α) ↾ FV(ψ)`. -/
def resP : Program := call restrFvlP (pair (call envP (fst arg)) (snd arg))
/-- `⟪⟪φ, α⟫, ⟪ψ, w⟫⟫ ↦ (env φ α ∪ {w}) ↾ FV(ψ)`. -/
def resAllP : Program := call restrFvlP (pair (snoc (call envP (fst arg)) (snd (snd arg))) (fst (snd arg)))

end programs

/-- `Legal(φ, α)`. -/
def legal2F : Semisentence ℒₒᵣ 2 := “f al. ∃ p, !pairDef p f al ∧ !legalF p”
/-- `val_α(a) = val_α(b)`, the values under the environment of `(φ, α)`. -/
def atomVal2F : Semisentence ℒₒᵣ 4 :=
  “f al a b. ∃ p x, !pairDef p f al ∧ !(binaryApp tvP) x p a ∧ !(binaryApp tvP) x p b”
/-- `β = (env φ α) ↾ FV(ψ)`. -/
def res2F : Semisentence ℒₒᵣ 4 := “be f al g. ∃ p, !pairDef p f al ∧ !(binaryApp resP) be p g”
/-- `β = (env φ α ∪ {(v, a)}) ↾ FV(ψ)`. -/
def resAll2F : Semisentence ℒₒᵣ 6 :=
  “be f al g v a. ∃ p w, !pairDef p f al ∧ !pairDef w v a ∧ !(ternaryApp resAllP) be p g w”

section evals
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] theorem eval_resP (f α g : V) : resP.eval ⟪⟪f, α⟫, g⟫ = Witness.restr (zipEnv (fvl f) α) (fvl g) := by
  simp [resP]

@[simp] theorem eval_resAllP (f α g w : V) :
    resAllP.eval ⟪⟪f, α⟫, ⟪g, w⟫⟫ = Witness.restr (concat (zipEnv (fvl f) α) w) (fvl g) := by
  simp [resAllP]

@[simp] theorem eval_legal2F (v : Fin 2 → V) : Semiformula.Evalbm V v legal2F ↔ Legal (v 0) (v 1) := by
  simp [legal2F]

@[simp] theorem eval_atomVal2F (v : Fin 4 → V) :
    Semiformula.Evalbm V v atomVal2F ↔
      tvalE (zipEnv (fvl (v 0)) (v 1)) (v 2) = tvalE (zipEnv (fvl (v 0)) (v 1)) (v 3) := by
  simp [atomVal2F]

@[simp] theorem eval_res2F (v : Fin 4 → V) :
    Semiformula.Evalbm V v res2F ↔ v 0 = Witness.restr (zipEnv (fvl (v 1)) (v 2)) (fvl (v 3)) := by
  simp [res2F]

@[simp] theorem eval_resAll2F (v : Fin 6 → V) :
    Semiformula.Evalbm V v resAll2F ↔
      v 0 = Witness.restr (concat (zipEnv (fvl (v 1)) (v 2)) ⟪v 4, v 5⟫) (fvl (v 3)) := by
  simp [resAll2F]

end evals

/-- `D(φ, α)` only at legal pairs. -/
def cs2Legal : Sentence L2 := “∀ f al, !dr f al → !(lift2 legal2F) f al”
/-- Equations. -/
def cs2Atom : Sentence L2 :=
  “∀ a b al f, !(lift2 eqGraph) f a b → !(lift2 legal2F) f al → (!dr f al ↔ !(lift2 atomVal2F) f al a b)”
/-- Negation: keep the assignment. -/
def cs2Neg : Sentence L2 :=
  “∀ g al f, !(lift2 (unaryApp (Program.neg .arg))) f g → !(lift2 legal2F) f al → (!dr f al ↔ ¬!dr g al)”
/-- Conjunction: restrict the assignment to the free variables of each conjunct. -/
def cs2And : Sentence L2 :=
  “∀ g h al f, !(lift2 conjGraph) f g h → !(lift2 legal2F) f al →
    (!dr f al ↔ ((∀ be, !(lift2 res2F) be f al g → !dr g be) ∧ (∀ ga, !(lift2 res2F) ga f al h → !dr h ga)))”
/-- Universal quantifier: every value `a` for `v`, the extended assignment restricted to
`FV(θ)`; vacuous binders included. -/
def cs2All : Sentence L2 :=
  “∀ v g al f, !(lift2 allGraph) f v g → !(lift2 legal2F) f al →
    (!dr f al ↔ ∀ a be, !(lift2 resAll2F) be f al g v a → !dr g be)”

/-- The clauses of `CS⁻` with the binary symbol `D`. -/
def cs2Sentence : Sentence L2 := cs2Legal ⋏ (cs2Atom ⋏ (cs2Neg ⋏ (cs2And ⋏ cs2All)))

/-- `CS⁻` in `L2` over `PAL2` (no REG, no induction involving `D`). -/
def CSminus2 : Theory L2 := PAL2 + {cs2Sentence}

theorem PAL2_sub_CSminus2 : PAL2 ⊆ CSminus2 := Set.subset_union_left

section models
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {D : V → V → Prop}

theorem models_cs2Sentence : (expanded2 D).toStruc ⊧ cs2Sentence ↔ CSClauses D := by
  letI expV := expanded2 D
  change (V ⊧ₘ cs2Legal ∧ V ⊧ₘ cs2Atom ∧ V ⊧ₘ cs2Neg ∧ V ⊧ₘ cs2And ∧ V ⊧ₘ cs2All) ↔ _
  simp [models_iff, expV, cs2Legal, cs2Atom, cs2Neg, cs2And, cs2All, eqGraph, conjGraph, allGraph]
  constructor
  · rintro ⟨l, a, n, c, q⟩
    exact ⟨l, fun a' b α h => a a' b α h, fun p α h => n p α h, fun p q α h => c p q α h,
      fun v p α h => q v p α h⟩
  · intro cs
    exact ⟨cs.legal, cs.atom, cs.neg, cs.and, cs.allQ⟩

end models

theorem models_CSminus2 {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {D : V → V → Prop} :
    (expanded2 D).toStruc ⊧* CSminus2 ↔ CSClauses D := by
  letI expV := expanded2 D
  change V ⊧ₘ* CSminus2 ↔ _
  constructor
  · intro h
    obtain ⟨-, h2⟩ := ModelsTheory.add_iff.mp h
    exact models_cs2Sentence.mp (modelsTheory_iff.mp h2 (Set.mem_singleton _))
  · intro cs
    refine ModelsTheory.add_iff.mpr ⟨models_PAL2_expanded D, modelsTheory_iff.mpr fun hτ => ?_⟩
    rw [Set.mem_singleton_iff.mp hτ]
    exact models_cs2Sentence.mpr cs

/-! ### Derivability transfer between the unary and the binary `CS⁻` -/

/-- Every theorem of the binary `CS⁻`, with `D(x, y)` read as `S(⟨x, y⟩)`, is a theorem of
round 6's `CS⁻` (`T` read on pairs). -/
theorem CSminus2_to_CSminus (φ : Sentence L2) (h : CSminus2 ⊢ φ) : CSminus ⊢ substD DofS φ := by
  apply proveInPA PAL_sub_CSminus
  intro W _ _ S hm
  have cs := models_CSminus.mp hm
  rw [models_substD]
  have e : relOf S DofS = fun f α => S ⟪f, α⟫ := funext fun f => funext fun α => propext (relOf_DofS S f α)
  have hm' : (expanded2 (relOf S DofS)).toStruc ⊧* CSminus2 := by rw [models_CSminus2, e]; exact cs
  letI := expanded2 (relOf S DofS)
  exact models_of_provable (M := W) hm' h

/-- Every theorem of round 6's `CS⁻`, with `S(z)` read as `D(π₁ z, π₂ z)`, is a theorem of
the binary `CS⁻`. -/
theorem CSminus_to_CSminus2 (φ : Sentence L) (h : CSminus ⊢ φ) : CSminus2 ⊢ substS SofD φ := by
  apply proveInPA2 PAL2_sub_CSminus2
  intro W _ _ D hm
  have cs := models_CSminus2.mp hm
  rw [models_substS]
  have e : (fun f α => predOf2 D SofD ⟪f, α⟫) = D := by
    funext f α; rw [predOf2_SofD, pi₁_pair, pi₂_pair]
  have hm' : (expanded (predOf2 D SofD)).toStruc ⊧* CSminus := by rw [models_CSminus, e]; exact cs
  letI := expanded (predOf2 D SofD)
  exact models_of_provable (M := W) hm' h

end PropSnd.Five
