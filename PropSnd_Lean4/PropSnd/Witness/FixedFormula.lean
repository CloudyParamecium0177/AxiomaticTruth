import PropSnd.Hilbert.LogicalTree
import PropSnd.Hilbert.PolyTruth

/-!
# Round 5 (N2): disquotation of fixed standard arithmetic formulas over a witness class

Paper 2, §5 (proof of Theorem `general` and of Proposition `witness-classes`): "Each
fixed standard arithmetic formula is disquoted according to the values of its
closed-term parameters. The proof is external induction on that formula …". Paper 3,
display (fixed): for each fixed standard arithmetical formula `R(x⃗)`,
`T(R(t⃗)) ↔ R(t⃗°)` uniformly in internal closed terms `t⃗`.

**Witness classes.** `W : V → Prop` is a witness class if its members are closed term
codes and every number is the value of a member (`WitnessClass`). The clauses
`WClauses W T` are the value clause for closed equations, the Boolean clauses, and

    T(∀v θ) ↔ ∀ t (W(t) → T(θ[t/v]))      whenever ∀v θ is a sentence,

vacuous quantification included. The clauses of the earlier rounds are the two
instances: successor numerals (`Clauses`, rounds 1–2) and all closed terms
(`TermClauses`, round 3); see `wclauses_num_iff`, `wclauses_term_iff`.

**Presentation.** The internal codes of the project have the primitive logical symbols
`=`, `¬`, `∧`, `∀`; `∨` and `∃` are the fixed abbreviations `Code.or`, `Code.exQ`
(`¬,∧,∀` presentation, decision D1 of round 5). The fixed formulas are the formulas
`Semisentence ℒₒᵣ n` of Foundation. They are translated into internal codes by `qf`:
`1 ↦ S0`, `s < t ↦ ∃z (Sz + s = t)`, `⊤ ↦ 0=0`, `⊥ ↦ ¬ 0=0`, `∨` and `∃` by the
abbreviations. The de Bruijn slot `#i` of the formula is coded by an arbitrary term code
`a i` (a variable code for a quotation with free variables, a closed term code for an
instance). A binder introduced at arity `n` gets the variable name `b + n`; `b` is a
standard number above all slot names, so binders never clash with slots and nested
binders have distinct names.

**Results.** All in an arbitrary model `V` of PA, for internal codes.
* `replace_qf`: substituting into a quotation acts on the slot codes only, as long as the
  substituted variable is not a binder name in whose scope a slot code changes.
* `sent_qf`: an instance by closed terms is a sentence (for every fixed formula).
* `truth_qf`: **disquotation.** For `WitnessClass W` and `WClauses W T`, every fixed
  formula `φ` and all closed term codes `a`, `T(qf b a φ) ↔ φ(a°)`, the right side in
  the arithmetic structure of `V`. The proof is a Lean induction on the fixed standard
  formula `φ` (external induction); each step opens one truth clause. There is no
  induction over internal codes involving `T`, and no truth definition.
* `subst_quote`: substituting closed terms for the slot names of a quotation, one at a
  time and in any order, yields the instance `qf b a φ`.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Witness classes and the clauses `CT⁻_W` (model level) -/

/-- `W` consists of closed term codes and names every number. -/
structure WitnessClass (W : V → Prop) : Prop where
  closed : ∀ t, W t → Code.ClosedTerm t
  cover : ∀ a, ∃ t, W t ∧ value t = a

/-- The clauses of `CT⁻_W` without typing: closed equations, Boolean clauses and the
`W`-clause for `∀` on sentences (vacuous quantification included). -/
structure WClauses (W : V → Prop) (T : V → Prop) : Prop extends AtomBool T where
  allQ : ∀ v f, Sent (Code.allQ v f) → (T (Code.allQ v f) ↔ ∀ t, W t → T (replace v t f))

/-- Successor numerals. -/
def Wnum (t : V) : Prop := ∃ a, t = num a

theorem witnessClass_num : WitnessClass (Wnum (V := V)) :=
  ⟨fun _ ⟨a, h⟩ => h ▸ num_closed a, fun a => ⟨num a, ⟨a, rfl⟩, val_num a⟩⟩

theorem witnessClass_term : WitnessClass (Code.ClosedTerm (V := V)) :=
  ⟨fun _ h => h, fun a => ⟨num a, num_closed a, val_num a⟩⟩

/-- The numeral clauses of rounds 1–2 are the clauses for `W = Wnum`. -/
theorem wclauses_num_iff (T : V → Prop) : WClauses Wnum T ↔ Clauses T := by
  constructor
  · intro cl
    exact ⟨cl.toAtomBool, fun v f h => (cl.allQ v f h).trans
      ⟨fun H a => H _ ⟨a, rfl⟩, fun H t ⟨a, e⟩ => e ▸ H a⟩⟩
  · intro cl
    exact ⟨cl.toAtomBool, fun v f h => (cl.allQ v f h).trans
      ⟨fun H t ⟨a, e⟩ => e ▸ H a, fun H a => H _ ⟨a, rfl⟩⟩⟩

/-- The closed-term clauses of round 3 are the clauses for `W = ClosedTerm`. -/
theorem wclauses_term_iff (T : V → Prop) : WClauses Code.ClosedTerm T ↔ TermClauses T :=
  ⟨fun cl => ⟨cl.toAtomBool, cl.allQ⟩, fun cl => ⟨cl.toAtomBool, cl.allQ⟩⟩

/-! ### Derived clauses -/

theorem sent_of_sent_neg {p : V} (h : Sent (Code.neg p)) : Sent p := by
  intro x r
  have := h x r
  rw [Code.sub_neg] at this
  exact neg_inj this

theorem sent_of_sent_and {p q : V} (h : Sent (Code.and p q)) : Sent p ∧ Sent q := by
  refine ⟨fun x r => ?_, fun x r => ?_⟩
  · have := h x r; rw [Code.sub_and] at this; exact (and_inj this).1
  · have := h x r; rw [Code.sub_and] at this; exact (and_inj this).2

theorem sent_of_sent_allQ {v p t : V} (h : Sent (Code.allQ v (Code.neg p))) (ht : Code.ClosedTerm t) :
    Sent (replace v t p) := by
  have := Subst.sentInstanceTerm h ht
  rw [Code.sub_neg] at this
  exact sent_of_sent_neg this

namespace WClauses
variable {W T : V → Prop} (cl : WClauses W T)
include cl

theorem truth_or {p q : V} (hp : Sent p) (hq : Sent q) : T (Code.or p q) ↔ T p ∨ T q := by
  have sn : ∀ x : V, Sent x → Sent (Code.neg x) := fun x h => sentNeg x h
  change T (Code.neg (Code.and (Code.neg p) (Code.neg q))) ↔ _
  rw [cl.neg _ (sentAnd _ _ (sn p hp) (sn q hq)), cl.and _ _ (sn p hp) (sn q hq),
    cl.neg _ hp, cl.neg _ hq]
  tauto

/-- The `∃` clause, in the `¬,∧,∀` presentation `∃v θ = ¬∀v¬θ`. -/
theorem truth_exQ (wc : WitnessClass W) {v p : V} (h : Sent (Code.exQ v p)) :
    T (Code.exQ v p) ↔ ∃ t, W t ∧ T (replace v t p) := by
  have h1 : Sent (Code.allQ v (Code.neg p)) := sent_of_sent_neg h
  change T (Code.neg (Code.allQ v (Code.neg p))) ↔ _
  rw [cl.neg _ h1, cl.allQ _ _ h1]
  have : ∀ t, W t → (T (replace v t (Code.neg p)) ↔ ¬ T (replace v t p)) := fun t ht => by
    rw [Code.sub_neg]; exact cl.neg _ (sent_of_sent_allQ h1 (wc.closed t ht))
  constructor
  · intro H; by_contra H'; exact H fun t ht => (this t ht).mpr fun hT => H' ⟨t, ht, hT⟩
  · rintro ⟨t, ht, hT⟩ H; exact (this t ht).mp (H t ht) hT

end WClauses

/-! ### Quotation of fixed formulas -/

/-- Term quotation: the slot `#i` is coded by the term code `a i`; `1` is `S0`. -/
noncomputable def qt (a : Fin n → V) : Semiterm ℒₒᵣ Empty n → V
  | #i => a i
  | &x => x.elim
  | .func .zero _ => 0
  | .func .one _ => Code.succ 0
  | .func .add v => Code.add (qt a (v 0)) (qt a (v 1))
  | .func .mul v => Code.mul (qt a (v 0)) (qt a (v 1))

/-- The code of `s < t` as `∃z (Sz + s = t)`, with bound variable `z`. -/
noncomputable def qlt (z s t : V) : V :=
  Code.exQ z (Code.eqn (Code.add (Code.succ (variableTerm z)) s) t)

/-- The binder name used at arity `n`. -/
abbrev bname (b n : ℕ) : V := ((b + n : ℕ) : V)

/-- Formula quotation. Slot `#i` is coded by `a i`; the binder introduced at arity `n`
is the variable `b + n`. -/
noncomputable def qf (b : ℕ) : {n : ℕ} → (Fin n → V) → Semisentence ℒₒᵣ n → V
  | _, _, .verum => Code.eqn 0 0
  | _, _, .falsum => Code.neg (Code.eqn 0 0)
  | _, a, .rel .eq v => Code.eqn (qt a (v 0)) (qt a (v 1))
  | n, a, .rel .lt v => qlt (bname b n) (qt a (v 0)) (qt a (v 1))
  | _, a, .nrel .eq v => Code.neg (Code.eqn (qt a (v 0)) (qt a (v 1)))
  | n, a, .nrel .lt v => Code.neg (qlt (bname b n) (qt a (v 0)) (qt a (v 1)))
  | _, a, .and φ ψ => Code.and (qf b a φ) (qf b a ψ)
  | _, a, .or φ ψ => Code.or (qf b a φ) (qf b a ψ)
  | n, a, .all φ => Code.allQ (bname b n) (qf b (variableTerm (bname b n) :> a) φ)
  | n, a, .ex φ => Code.exQ (bname b n) (qf b (variableTerm (bname b n) :> a) φ)

/-- Quotation with free variables: slot `i` is the variable `ν i`. -/
noncomputable def quote (b : ℕ) (ν : Fin n → V) (φ : Semisentence ℒₒᵣ n) : V :=
  qf b (fun i => variableTerm (ν i)) φ

/-! ### Substitution into quotations -/

theorem replaceTerm_qt (x r : V) (a : Fin n → V) : ∀ t : Semiterm ℒₒᵣ Empty n,
    replaceTerm x r (qt a t) = qt (fun i => replaceTerm x r (a i)) t
  | #i => rfl
  | &x => x.elim
  | .func .zero _ => by simp [qt]
  | .func .one _ => by simp [qt]
  | .func .add v => by simp [qt, replaceTerm_qt x r a (v 0), replaceTerm_qt x r a (v 1)]
  | .func .mul v => by simp [qt, replaceTerm_qt x r a (v 0), replaceTerm_qt x r a (v 1)]

theorem value_qt (a : Fin n → V) : ∀ t : Semiterm ℒₒᵣ Empty n,
    value (qt a t) = Semiterm.valbm V (fun i => value (a i)) t
  | #i => by simp [qt]
  | &x => x.elim
  | .func .zero v => by simp [qt]; rfl
  | .func .one v => by simp [qt]; rfl
  | .func .add v => by simp [qt, value_qt a (v 0), value_qt a (v 1), Semiterm.val_func]; rfl
  | .func .mul v => by simp [qt, value_qt a (v 0), value_qt a (v 1), Semiterm.val_func]; rfl

theorem closed_qt {a : Fin n → V} (ha : ∀ i, Code.ClosedTerm (a i)) (t : Semiterm ℒₒᵣ Empty n) :
    Code.ClosedTerm (qt a t) := by
  intro x r
  rw [replaceTerm_qt]
  congr 1; funext i; exact ha i x r

private theorem replace_qlt (x r z s t : V) :
    replace x r (qlt z s t) =
      if z = x then qlt z s t else qlt z (replaceTerm x r s) (replaceTerm x r t) := by
  by_cases e : z = x
  · simp [qlt, Code.exQ, e]
  · simp [qlt, Code.exQ, e]

theorem bname_inj {b n m : ℕ} (h : (bname b n : V) = bname b m) : n = m := by
  simpa [bname] using h

/-- Substitution into a quotation. Hypothesis: whenever `x` is a binder name of the
quotation (arity `≥ n`), the substitution leaves every slot code unchanged. -/
theorem replace_qf (b : ℕ) (x r : V) : ∀ {n : ℕ} (a : Fin n → V) (φ : Semisentence ℒₒᵣ n),
    (∀ m : ℕ, n ≤ m → x = bname b m → ∀ i, replaceTerm x r (a i) = a i) →
      replace x r (qf b a φ) = qf b (fun i => replaceTerm x r (a i)) φ
  | _, _, .verum, _ => by simp [qf]
  | _, _, .falsum, _ => by simp [qf]
  | _, a, .rel .eq v, _ => by simp [qf, replaceTerm_qt]
  | n, a, .rel .lt v, H => by
    simp only [qf, replace_qlt, replaceTerm_qt]
    split_ifs with e
    · have : (fun i => replaceTerm x r (a i)) = a := funext (H n le_rfl e.symm)
      rw [this]
    · rfl
  | _, a, .nrel .eq v, _ => by simp [qf, replaceTerm_qt]
  | n, a, .nrel .lt v, H => by
    simp only [qf, Code.sub_neg, replace_qlt, replaceTerm_qt]
    split_ifs with e
    · have : (fun i => replaceTerm x r (a i)) = a := funext (H n le_rfl e.symm)
      rw [this]
    · rfl
  | _, a, .and φ ψ, H => by simp [qf, replace_qf b x r a φ H, replace_qf b x r a ψ H]
  | _, a, .or φ ψ, H => by
    simp [qf, Code.or, Sequent.Connectives.or, Code.conn, replace_qf b x r a φ H, replace_qf b x r a ψ H]
  | n, a, .all φ, H => by
    by_cases e : bname b n = x
    · have : (fun i => replaceTerm x r (a i)) = a := funext (H n le_rfl e.symm)
      simp [qf, e, this]
    · have H' : ∀ m : ℕ, n + 1 ≤ m → x = bname b m →
          ∀ i, replaceTerm x r ((variableTerm (bname b n) :> a) i) = (variableTerm (bname b n) :> a) i := by
        intro m hm hx i
        cases i using Fin.cases with
        | zero =>
          show replaceTerm x r (variableTerm (bname b n)) = variableTerm (bname b n)
          rw [Code.sub_variableTerm, if_neg e]
        | succ j => exact H m (Nat.le_of_succ_le hm) hx j
      have hc : (fun i => replaceTerm x r ((variableTerm (bname b n) :> a) i)) =
          (variableTerm (bname b n) :> fun i => replaceTerm x r (a i)) := by
        funext i
        cases i using Fin.cases with
        | zero =>
          show replaceTerm x r (variableTerm (bname b n)) = variableTerm (bname b n)
          rw [Code.sub_variableTerm, if_neg e]
        | succ j => simp
      simp only [qf]
      rw [Code.sub_allQ, if_neg e, replace_qf b x r _ φ H', hc]
  | n, a, .ex φ, H => by
    by_cases e : bname b n = x
    · have : (fun i => replaceTerm x r (a i)) = a := funext (H n le_rfl e.symm)
      simp [qf, Code.exQ, e, this]
    · have H' : ∀ m : ℕ, n + 1 ≤ m → x = bname b m →
          ∀ i, replaceTerm x r ((variableTerm (bname b n) :> a) i) = (variableTerm (bname b n) :> a) i := by
        intro m hm hx i
        cases i using Fin.cases with
        | zero =>
          show replaceTerm x r (variableTerm (bname b n)) = variableTerm (bname b n)
          rw [Code.sub_variableTerm, if_neg e]
        | succ j => exact H m (Nat.le_of_succ_le hm) hx j
      have hc : (fun i => replaceTerm x r ((variableTerm (bname b n) :> a) i)) =
          (variableTerm (bname b n) :> fun i => replaceTerm x r (a i)) := by
        funext i
        cases i using Fin.cases with
        | zero =>
          show replaceTerm x r (variableTerm (bname b n)) = variableTerm (bname b n)
          rw [Code.sub_variableTerm, if_neg e]
        | succ j => simp
      simp only [qf, Code.exQ, Code.sub_neg]
      rw [Code.sub_allQ, if_neg e, Code.sub_neg, replace_qf b x r _ φ H', hc]

/-- An instance of a fixed formula by closed term codes is a sentence. -/
theorem sent_qf (b : ℕ) {a : Fin n → V} (ha : ∀ i, Code.ClosedTerm (a i))
    (φ : Semisentence ℒₒᵣ n) : Sent (qf b a φ) := by
  intro x r
  rw [replace_qf b x r a φ (fun _ _ _ i => ha i x r)]
  congr 1; funext i; exact ha i x r

/-- Substitution of one slot name, when the slot names lie below the binder names. -/
theorem replace_qf_slot (b : ℕ) {x : V} (hx : ∀ m : ℕ, x ≠ bname b m) (r : V)
    (a : Fin n → V) (φ : Semisentence ℒₒᵣ n) :
    replace x r (qf b a φ) = qf b (fun i => replaceTerm x r (a i)) φ :=
  replace_qf b x r a φ fun m _ e => absurd e (hx m)

/-! ### Disquotation -/

private theorem exists_succ_add_iff (p q : V) : (∃ c : V, c + 1 + p = q) ↔ p < q := by
  constructor
  · rintro ⟨c, rfl⟩
    calc p < p + 1 := lt_add_one p
      _ ≤ c + 1 + p := by rw [add_comm (c + 1) p]; exact add_le_add_left (le_add_self) p
  · intro h
    have h1 : p + 1 ≤ q := (lt_iff_succ_le).mp h
    refine ⟨q - (p + 1), ?_⟩
    have := add_tsub_cancel_of_le h1
    calc q - (p + 1) + 1 + p = (p + 1) + (q - (p + 1)) := by
          rw [add_assoc, add_comm 1 p, add_comm]
      _ = q := this

private theorem cons_value (t : V) (a : Fin n → V) :
    (fun i => value ((t :> a) i)) = (value t :> fun i => value (a i)) := by
  funext i; cases i using Fin.cases <;> simp

private theorem inst_qf (b : ℕ) {n : ℕ} (a : Fin n → V) (ha : ∀ i, Code.ClosedTerm (a i))
    (φ : Semisentence ℒₒᵣ (n + 1)) (t : V) :
    replace (bname b n) t (qf b (variableTerm (bname b n) :> a) φ) = qf b (t :> a) φ := by
  rw [replace_qf b _ t _ φ ?_]
  · congr 1; funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa using ha j _ t
  · intro m hm e
    exact absurd (bname_inj e) (by omega)

private theorem closed_cons {t : V} (ht : Code.ClosedTerm t) {a : Fin n → V}
    (ha : ∀ i, Code.ClosedTerm (a i)) : ∀ i, Code.ClosedTerm ((t :> a) i) := by
  intro i; cases i using Fin.cases
  · exact ht
  · exact ha _

section disquotation
variable {W T : V → Prop} (wc : WitnessClass W) (cl : WClauses W T)
include wc cl

omit wc in
private theorem truth_rel_eq (b : ℕ) {n : ℕ} (a : Fin n → V) (ha : ∀ i, Code.ClosedTerm (a i))
    (v : Fin 2 → Semiterm ℒₒᵣ Empty n) :
    T (qf b a (.rel Language.ORing.Rel.eq v)) ↔ Semiformula.Evalbm V (fun i => value (a i)) (.rel Language.ORing.Rel.eq v) := by
  simp only [qf]
  rw [cl.atom _ _ (closed_qt ha _) (closed_qt ha _), value_qt, value_qt]
  exact Iff.rfl

private theorem truth_rel_lt (b : ℕ) {n : ℕ} (a : Fin n → V) (ha : ∀ i, Code.ClosedTerm (a i))
    (v : Fin 2 → Semiterm ℒₒᵣ Empty n) :
    T (qf b a (.rel Language.ORing.Rel.lt v)) ↔
      Semiformula.Evalbm V (fun i => value (a i)) (.rel Language.ORing.Rel.lt v) := by
  have hs : Sent (qlt (bname b n) (qt a (v 0)) (qt a (v 1))) := sent_qf b ha (.rel .lt v)
  simp only [qf]
  rw [qlt, cl.truth_exQ wc hs]
  have c0 := closed_qt ha (v 0); have c1 := closed_qt ha (v 1)
  have key : ∀ t, W t → (T (replace (bname b n) t
      (Code.eqn (Code.add (Code.succ (variableTerm (bname b n))) (qt a (v 0))) (qt a (v 1)))) ↔
        value t + 1 + value (qt a (v 0)) = value (qt a (v 1))) := by
    intro t ht
    rw [Code.sub_eqn, Code.sub_add, Code.sub_succ, Code.sub_variableTerm, if_pos rfl, c0, c1]
    rw [cl.atom _ _ ?_ c1]
    · simp
    · intro x r; simp [wc.closed t ht x r, c0 x r]
  have e1 : (∃ t, W t ∧ T (replace (bname b n) t
      (Code.eqn (Code.add (Code.succ (variableTerm (bname b n))) (qt a (v 0))) (qt a (v 1))))) ↔
        ∃ c : V, c + 1 + value (qt a (v 0)) = value (qt a (v 1)) := by
    constructor
    · rintro ⟨t, ht, h⟩; exact ⟨_, (key t ht).mp h⟩
    · rintro ⟨c, h⟩; obtain ⟨t, ht, rfl⟩ := wc.cover c; exact ⟨t, ht, (key t ht).mpr h⟩
  rw [e1, exists_succ_add_iff, value_qt, value_qt]
  exact Iff.rfl

/-- **Disquotation** of a fixed standard formula `φ` at closed term codes `a`:
`T(φ(a)) ↔ φ(a°)`. External induction on `φ` (a Lean induction on the fixed formula). -/
theorem truth_qf (b : ℕ) : ∀ {n : ℕ} (φ : Semisentence ℒₒᵣ n) (a : Fin n → V)
    (_ : ∀ i, Code.ClosedTerm (a i)),
    T (qf b a φ) ↔ Semiformula.Evalbm V (fun i => value (a i)) φ
  | _, .verum, a, ha => by
    change T (Code.eqn 0 0) ↔ Semiformula.Evalbm V _ ⊤
    simp only [LogicalConnective.HomClass.map_top, Prop.top_eq_true, iff_true]
    exact (cl.atom 0 0 (fun _ _ => Code.sub_zero _ _) (fun _ _ => Code.sub_zero _ _)).mpr rfl
  | _, .falsum, a, ha => by
    have hs : Sent (Code.eqn (0 : V) 0) := sent_qf b ha .verum
    change T (Code.neg (Code.eqn 0 0)) ↔ Semiformula.Evalbm V _ ⊥
    simp only [LogicalConnective.HomClass.map_bot, Prop.bot_eq_false, iff_false]
    rw [cl.neg _ hs]
    exact not_not.mpr ((cl.atom 0 0 (fun _ _ => Code.sub_zero _ _) (fun _ _ => Code.sub_zero _ _)).mpr rfl)
  | _, .rel .eq v, a, ha => truth_rel_eq cl b a ha v
  | _, .rel .lt v, a, ha => truth_rel_lt wc cl b a ha v
  | _, .nrel .eq v, a, ha => by
    have hs := sent_qf b ha (.rel .eq v)
    have ih := truth_rel_eq cl b a ha v
    simp only [qf] at hs ih ⊢
    rw [cl.neg _ hs, ih]
    exact Iff.rfl
  | _, .nrel .lt v, a, ha => by
    have hs := sent_qf b ha (.rel .lt v)
    have ih := truth_rel_lt wc cl b a ha v
    simp only [qf] at hs ih ⊢
    rw [cl.neg _ hs, ih]
    exact Iff.rfl
  | _, .and φ ψ, a, ha => by
    have ih1 := truth_qf b φ a ha
    have ih2 := truth_qf b ψ a ha
    change T (Code.and (qf b a φ) (qf b a ψ)) ↔ Semiformula.Evalbm V _ (φ ⋏ ψ)
    rw [cl.and _ _ (sent_qf b ha φ) (sent_qf b ha ψ), ih1, ih2]
    simp
  | _, .or φ ψ, a, ha => by
    have ih1 := truth_qf b φ a ha
    have ih2 := truth_qf b ψ a ha
    change T (Code.or (qf b a φ) (qf b a ψ)) ↔ Semiformula.Evalbm V _ (φ ⋎ ψ)
    rw [cl.truth_or (sent_qf b ha φ) (sent_qf b ha ψ), ih1, ih2]
    simp
  | n, .all φ, a, ha => by
    have ih : ∀ t, W t → (T (qf b (t :> a) φ) ↔
        Semiformula.Evalbm V (value t :> fun i => value (a i)) φ) := by
      intro t ht
      rw [truth_qf b φ (t :> a) (closed_cons (wc.closed t ht) ha), cons_value]
    have hs : Sent (qf b a (.all φ)) := sent_qf b ha _
    change Sent (Code.allQ (bname b n) (qf b (variableTerm (bname b n) :> a) φ)) at hs
    change T (Code.allQ (bname b n) (qf b (variableTerm (bname b n) :> a) φ)) ↔
      Semiformula.Evalbm V _ (∀' φ)
    rw [cl.allQ _ _ hs, Semiformula.eval_all]
    constructor
    · intro H c
      obtain ⟨t, ht, rfl⟩ := wc.cover c
      exact (ih t ht).mp (inst_qf b a ha φ t ▸ H t ht)
    · intro H t ht
      rw [inst_qf b a ha φ t]
      exact (ih t ht).mpr (H _)
  | n, .ex φ, a, ha => by
    have ih : ∀ t, W t → (T (qf b (t :> a) φ) ↔
        Semiformula.Evalbm V (value t :> fun i => value (a i)) φ) := by
      intro t ht
      rw [truth_qf b φ (t :> a) (closed_cons (wc.closed t ht) ha), cons_value]
    have hs : Sent (qf b a (.ex φ)) := sent_qf b ha _
    change Sent (Code.exQ (bname b n) (qf b (variableTerm (bname b n) :> a) φ)) at hs
    change T (Code.exQ (bname b n) (qf b (variableTerm (bname b n) :> a) φ)) ↔
      Semiformula.Evalbm V _ (∃' φ)
    rw [cl.truth_exQ wc hs, Semiformula.eval_ex]
    constructor
    · rintro ⟨t, ht, h⟩
      rw [inst_qf b a ha φ t] at h
      exact ⟨_, (ih t ht).mp h⟩
    · rintro ⟨c, h⟩
      obtain ⟨t, ht, rfl⟩ := wc.cover c
      exact ⟨t, ht, (inst_qf b a ha φ t).symm ▸ (ih t ht).mpr h⟩

end disquotation

/-! ### The two instances -/

/-- Disquotation for the numeral clauses of rounds 1–2 (`W` = successor numerals). -/
theorem truth_qf_num {T : V → Prop} (cl : Clauses T) (b : ℕ) (φ : Semisentence ℒₒᵣ n)
    (a : Fin n → V) (ha : ∀ i, Code.ClosedTerm (a i)) :
    T (qf b a φ) ↔ Semiformula.Evalbm V (fun i => value (a i)) φ :=
  truth_qf witnessClass_num ((wclauses_num_iff T).mpr cl) b φ a ha

/-- Disquotation for the closed-term clauses of round 3 (`W` = all closed terms). -/
theorem truth_qf_term {T : V → Prop} (cl : TermClauses T) (b : ℕ) (φ : Semisentence ℒₒᵣ n)
    (a : Fin n → V) (ha : ∀ i, Code.ClosedTerm (a i)) :
    T (qf b a φ) ↔ Semiformula.Evalbm V (fun i => value (a i)) φ :=
  truth_qf witnessClass_term ((wclauses_term_iff T).mpr cl) b φ a ha

end PropSnd.Witness
