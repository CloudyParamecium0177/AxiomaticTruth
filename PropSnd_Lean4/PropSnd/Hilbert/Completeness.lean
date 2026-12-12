import PropSnd.Hilbert.Derived
import PropSnd.Hilbert.Reverse
import PropSnd.Arithmetic.Valuation

/-!
# Round 4: Appendix B of the propositional soundness paper inside PA

Appendix B: `PA ⊢ Sent(e) → (Val_prop(e) ↔ Pr^prop_∅(e))`.

This file is new in round 4. It uses the round-2 Hilbert calculus of
`Hilbert/Calculus.lean` unchanged (Rosser's three schemes, the fifteen fixed
convenient schemes, modus ponens) and the round-1 truth-table evaluation
`TruthTable.Sat` of `Arithmetic/Valuation.lean` unchanged.

Everything is stated for an arbitrary model `V` of PA: the formula `e`, its list of
letters, the assignments and the internal proofs may all be nonstandard.

**Letters.** `Occ x f` says that the code `x` is a letter of the Boolean skeleton of
`f`: equations and quantified formulas are letters; `¬` and `∧` are looked through.
`letters e` lists the letters of `e` in increasing code order, so distinct letters
are identified by literal code identity; `r = len (letters e)`.

**Assignments.** An assignment is a number `a < 2^r`; letter number `i` is true when
bit `i` of `a` is set. `asg e a` is the corresponding set of true letters and
`ValProp e` says that every assignment below `2^r` evaluates `e` to true, with the
round-1 evaluation `Sat`.

**Soundness** is the round-2 argument (`propRef_of_thetaInduction`): bounded
induction on proof lines for the arithmetic predicate `Sat v`, here an instance of
PA induction since `Sat v` is an arithmetic formula.

**Completeness.** For an assignment `a` let `G(a)` be the left-nested conjunction
`⊤ ∧ s₀ ∧ … ∧ s_{r-1}` of the signed letters (`⊤ = ¬(¬(0=0) ∧ (0=0))`). By strong
PA induction on codes, every sentence `φ` whose letters are letters of `e` has an
internal proof of `G(a) → φ` or of `G(a) → ¬φ`, according to its value
(Kalmár's lemma). Fixed derivations handle `¬` and `∧`. If `e` is valid, every row
gives `G(a) → e`. Rows that differ only at their last letter are combined by the
case split on `ℓ ∨ ¬ℓ`; a PA induction on the number of eliminated letters ends
with `⊤ → e`, hence `e`. The proof differs from the paper's wording only in using
guarded implications `G → φ` instead of derivations from assumptions with the
deduction theorem; the paper's arithmetic induction on the skeleton, rows and
eliminated letters is carried out literally.
-/

namespace PropSnd.Hilbert.Complete
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Program
open Code (Sent)

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Letters of the Boolean skeleton -/

/-- Course-of-values step for `occ`: at code `k` with parameter `x`, the value is
`1` exactly when `x` is a letter of `k`. -/
def occStep : Program :=
  let d := quot k (constant 4)
  let m := modulo k (constant 4)
  condEq m one (entry acc d)
    (condEq m (constant 2) (condEq (entry acc (fst d)) one one (entry acc (snd d)))
      (condEq k par one zero))

/-- Input `⟪x, f⟫`. -/
def occProg : Program := byCode occStep (snd arg) (fst arg)

/-- `x` is a letter of the Boolean skeleton of `f`. -/
def Occ (x f : V) : Prop := occProg.eval ⟪x, f⟫ = 1

private theorem unfoldOcc (x f : V) :
    Occ x f ↔ occStep.eval ⟪f, ⟪tab occStep f x, x⟫⟫ = 1 := by
  simp [Occ, occProg, eval_below]

private theorem earlierOcc (x f a : V) (h : a < f) :
    nth (tab occStep f x) a = 1 ↔ Occ x a := by
  rw [tab_entry _ _ _ _ h, unfoldOcc]

private theorem occStep_eval (f hist x : V) :
    occStep.eval ⟪f, ⟪hist, x⟫⟫ = 1 ↔
      (if f % 4 = 1 then nth hist (f / 4) = 1 else if f % 4 = 2 then
        (nth hist (π₁ (f / 4)) = 1 ∨ nth hist (π₂ (f / 4)) = 1) else f = x) := by
  by_cases h : f % 4 = 1
  · simp [occStep, k, acc, par, h]
  · by_cases g : f % 4 = 2
    · by_cases l : nth hist (π₁ (f / 4)) = 1 <;> simp [occStep, k, acc, par, g, l]
    · by_cases e : f = x
      · subst e; simp [occStep, k, acc, par, h, g]
      · simp [occStep, k, acc, par, h, g, e]

@[simp] theorem occ_neg (x p : V) : Occ x (Code.neg p) ↔ Occ x p := by
  have d : (Code.neg p) / 4 = p := by simpa [Code.neg] using Code.tag_div p 1 (by decide)
  have m : (Code.neg p) % 4 = 1 := by simp [Code.neg]
  have l : p < Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
  rw [unfoldOcc, occStep_eval]
  simp [d, m, earlierOcc _ _ _ l]

@[simp] theorem occ_and (x p q : V) : Occ x (Code.and p q) ↔ Occ x p ∨ Occ x q := by
  have d : (Code.and p q) / 4 = ⟪p, q⟫ := by simpa [Code.and] using Code.tag_div ⟪p, q⟫ 2 (by decide)
  have m : (Code.and p q) % 4 = 2 := by simpa [Code.and] using Code.tag_mod ⟪p, q⟫ 2 (by decide)
  have l := Code.tag_lt ⟪p, q⟫ 2 (by decide)
  have lp : p < Code.and p q := (le_pair_left _ _).trans_lt l
  have lq : q < Code.and p q := (le_pair_right _ _).trans_lt l
  rw [unfoldOcc, occStep_eval]
  simp [m, d, earlierOcc _ _ _ lp, earlierOcc _ _ _ lq]

theorem occ_atom (x f : V) (h₁ : f % 4 ≠ 1) (h₂ : f % 4 ≠ 2) : Occ x f ↔ x = f := by
  rw [unfoldOcc, occStep_eval]; simp [h₁, h₂, eq_comm]

theorem occ_eqn (x t u : V) : Occ x (Code.eqn t u) ↔ x = Code.eqn t u := by
  have m : (Code.eqn t u) % 4 = 0 := by simp [Code.eqn]
  apply occ_atom <;> simp [m]

theorem occ_allQ (x v p : V) : Occ x (Code.allQ v p) ↔ x = Code.allQ v p := by
  have m : (Code.allQ v p) % 4 = 3 := by simpa [Code.allQ] using Code.tag_mod ⟪v, p⟫ 3 (by decide)
  apply occ_atom <;> rw [m] <;> exact_mod_cast (by decide)

/-- A code is a letter when it is neither a negation nor a conjunction. -/
def IsLetter (x : V) : Prop := x % 4 ≠ 1 ∧ x % 4 ≠ 2

instance occDef : Language.DefinableRel ℒₒᵣ (Occ (V := V)) := by
  unfold Occ; arith_def

/-- Letters of a sentence are lettered subsentences below it. -/
theorem occ_props (f : V) : ∀ x, Occ x f → x ≤ f ∧ IsLetter x ∧ (Sent f → Sent x) := by
  apply paStrong (P := fun f : V => ∀ x, Occ x f → x ≤ f ∧ IsLetter x ∧ (Sent f → Sent x))
  · unfold IsLetter; arith_def
  intro f ih x hx
  rcases Code.formulaCases f with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨v, p, rfl⟩
  · obtain rfl := (occ_eqn _ _ _).mp hx
    have m : (Code.eqn t u) % 4 = 0 := by simp [Code.eqn]
    exact ⟨le_rfl, by simp [IsLetter, m], id⟩
  · have l : p < Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
    obtain ⟨le, lt, s⟩ := ih p l x ((occ_neg _ _).mp hx)
    exact ⟨le.trans l.le, lt, fun h => s ((sent_neg_iff _).mp h)⟩
  · have l := Code.tag_lt ⟪p, q⟫ 2 (by decide)
    have lp : p < Code.and p q := (le_pair_left _ _).trans_lt l
    have lq : q < Code.and p q := (le_pair_right _ _).trans_lt l
    rcases (occ_and _ _ _).mp hx with h | h
    · obtain ⟨le, lt, s⟩ := ih p lp x h
      exact ⟨le.trans lp.le, lt, fun h => s ((sent_and_iff _ _).mp h).1⟩
    · obtain ⟨le, lt, s⟩ := ih q lq x h
      exact ⟨le.trans lq.le, lt, fun h => s ((sent_and_iff _ _).mp h).2⟩
  · obtain rfl := (occ_allQ _ _ _).mp hx
    have m : (Code.allQ v p) % 4 = 3 := by simpa [Code.allQ] using Code.tag_mod ⟪v, p⟫ 3 (by decide)
    refine ⟨le_rfl, ?_, id⟩
    simp only [IsLetter, m]; constructor <;> exact_mod_cast (by decide)

theorem occ_isLetter {x f : V} (h : IsLetter f) : Occ x f ↔ x = f := occ_atom x f h.1 h.2

/-! ### The list of letters, in increasing code order -/

/-- Step of the letter list: append the counter `k` when it is a letter of `e`. -/
def lettersStep : Program := condEq (call occProg (pair k par)) one (snoc acc k) acc

/-- Input `⟪n, e⟫`: the letters of `e` below `n`, in increasing order. -/
def lettersProg : Program := recN zero lettersStep

noncomputable def lettersUpTo (n e : V) : V := lettersProg.eval ⟪n, e⟫

@[simp] theorem lettersUpTo_zero (e : V) : lettersUpTo 0 e = 0 := by
  simp [lettersUpTo, lettersProg]

noncomputable instance (x f : V) : Decidable (Occ x f) := inferInstanceAs (Decidable (_ = _))

theorem lettersUpTo_succ (n e : V) :
    lettersUpTo (n+1) e = if Occ n e then concat (lettersUpTo n e) n else lettersUpTo n e := by
  unfold lettersUpTo lettersProg
  rw [eval_rec_succ]
  simp [lettersStep, k, acc, par]
  rfl

instance lettersUpToDef : Language.DefinableFunction₂ ℒₒᵣ (lettersUpTo (V := V)) := by
  unfold lettersUpTo; arith_def

/-- Entries are letters of `e` below `n`. -/
theorem lettersUpTo_entry (e n : V) :
    ∀ i < len (lettersUpTo n e), nth (lettersUpTo n e) i < n ∧ Occ (nth (lettersUpTo n e) i) e := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    intro i hi
    rw [lettersUpTo_succ] at hi ⊢
    by_cases o : Occ n e
    · rw [if_pos o] at hi ⊢; rw [len_concat] at hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
      · rw [concat_nth_lt _ _ h]
        exact ⟨lt_succ_iff_le.mpr (ih i h).1.le, (ih i h).2⟩
      · simp [o]
    · rw [if_neg o] at hi ⊢
      exact ⟨lt_succ_iff_le.mpr (ih i hi).1.le, (ih i hi).2⟩

/-- Every letter of `e` below `n` is an entry. -/
theorem lettersUpTo_complete (e n : V) :
    ∀ x < n, Occ x e → ∃ i < len (lettersUpTo n e), nth (lettersUpTo n e) i = x := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    intro x hx ox
    rw [lettersUpTo_succ]
    by_cases o : Occ n e
    · rw [if_pos o, len_concat]
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hx) with h | rfl
      · obtain ⟨i, hi, eq⟩ := ih x h ox
        exact ⟨i, lt_succ_iff_le.mpr hi.le, by rw [concat_nth_lt _ _ hi, eq]⟩
      · exact ⟨len (lettersUpTo x e), by simp, by simp⟩
    · rw [if_neg o]
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hx) with h | rfl
      · exact ih x h ox
      · exact absurd ox o

/-- The list is strictly increasing. -/
theorem lettersUpTo_mono (e n : V) :
    ∀ j < len (lettersUpTo n e), ∀ i < j, nth (lettersUpTo n e) i < nth (lettersUpTo n e) j := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    intro j hj i hij
    rw [lettersUpTo_succ] at hj ⊢
    by_cases o : Occ n e
    · rw [if_pos o] at hj ⊢; rw [len_concat] at hj
      have hi : i < len (lettersUpTo n e) := lt_of_lt_of_le hij (lt_succ_iff_le.mp hj)
      rw [concat_nth_lt _ _ hi]
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with h | rfl
      · rw [concat_nth_lt _ _ h]; exact ih j h i hij
      · simpa using (lettersUpTo_entry e n i hi).1
    · rw [if_neg o] at hj ⊢
      exact ih j hj i hij

/-- The letters of `e`. Every letter of `e` is at most `e`. -/
noncomputable def letters (e : V) : V := lettersUpTo (e+1) e

theorem occ_iff_mem_letters (e x : V) :
    Occ x e ↔ ∃ i < len (letters e), nth (letters e) i = x := by
  constructor
  · intro h
    exact lettersUpTo_complete e (e+1) x (lt_succ_iff_le.mpr (occ_props e x h).1) h
  · rintro ⟨i, hi, rfl⟩
    exact (lettersUpTo_entry e (e+1) i hi).2

theorem letters_occ (e : V) {i : V} (hi : i < len (letters e)) : Occ (nth (letters e) i) e :=
  (lettersUpTo_entry e (e+1) i hi).2

theorem letters_inj (e : V) {i j : V} (hi : i < len (letters e)) (hj : j < len (letters e))
    (h : nth (letters e) i = nth (letters e) j) : i = j := by
  rcases lt_trichotomy i j with l | rfl | l
  · exact absurd h (ne_of_lt (lettersUpTo_mono e (e+1) j hj i l))
  · rfl
  · exact absurd h.symm (ne_of_lt (lettersUpTo_mono e (e+1) i hi j l))

/-! ### Assignments below `2^r` and the internal validity predicate -/

theorem insert_eq_self_iff (i a : V) : insert i a = a ↔ i ∈ a :=
  ⟨fun h => h ▸ mem_insert i a, insert_eq_self_of_mem⟩

/-- Step: with parameter `⟪L, a⟫`, add the entry `L_k` when bit `k` of `a` is set. -/
def asgStep : Program := condEq (ins k (snd par)) (snd par) (ins (entry (fst par) k) acc) acc

/-- Input `⟪n, ⟪L, a⟫⟫`. -/
def asgProg : Program := recN zero asgStep

noncomputable def asgUpTo (n L a : V) : V := asgProg.eval ⟪n, ⟪L, a⟫⟫

theorem mem_asgUpTo (L a n : V) :
    ∀ x, x ∈ asgUpTo n L a ↔ ∃ i < n, i ∈ a ∧ nth L i = x := by
  induction n using paInd
  · unfold asgUpTo; arith_def
  case z => simp [asgUpTo, asgProg]
  case step n ih =>
    intro x
    have e : asgUpTo (n+1) L a =
        if insert n a = a then insert (nth L n) (asgUpTo n L a) else asgUpTo n L a := by
      unfold asgUpTo asgProg; rw [eval_rec_succ]; simp [asgStep, k, acc, par]
    rw [e]
    by_cases h : n ∈ a
    · rw [if_pos (insert_eq_self_of_mem h), mem_bitInsert_iff, ih]
      constructor
      · rintro (rfl | ⟨i, hi, ia, rfl⟩)
        · exact ⟨n, by simp, h, rfl⟩
        · exact ⟨i, lt_succ_iff_le.mpr hi.le, ia, rfl⟩
      · rintro ⟨i, hi, ia, rfl⟩
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
        · exact Or.inr ⟨i, l, ia, rfl⟩
        · exact Or.inl rfl
    · rw [if_neg (fun e => h ((insert_eq_self_iff n a).mp e)), ih]
      constructor
      · rintro ⟨i, hi, ia, rfl⟩; exact ⟨i, lt_succ_iff_le.mpr hi.le, ia, rfl⟩
      · rintro ⟨i, hi, ia, rfl⟩
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
        · exact ⟨i, l, ia, rfl⟩
        · exact absurd ia h

/-- The letters of `e` made true by the assignment `a`: letter number `i` is true
exactly when bit `i` of `a` is set. -/
noncomputable def asg (e a : V) : V := asgUpTo (len (letters e)) (letters e) a

open TruthTable in
/-- `Val_prop(e)`: every assignment `a < 2^r` to the `r` letters of `e` makes `e` true. -/
def ValProp (e : V) : Prop := ∀ a < Exp.exp (len (letters e)), Sat (asg e a) e

open TruthTable in
theorem sat_isLetter (v x : V) (h : IsLetter x) : Sat v x ↔ x ∈ v := by
  rcases Code.formulaCases x with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · exact satEq v t u
  · exact absurd (by simp [Code.neg]) h.1
  · exact absurd (by simpa [Code.and] using Code.tag_mod ⟪p, q⟫ 2 (by decide)) h.2
  · exact satAll v y p

open TruthTable in
/-- Letter number `i` of `e` is true under `a` exactly when bit `i` of `a` is set. -/
theorem sat_letter (e a : V) {i : V} (hi : i < len (letters e)) :
    Sat (asg e a) (nth (letters e) i) ↔ i ∈ a := by
  have lt := (occ_props e _ (letters_occ e hi)).2.1
  rw [sat_isLetter _ _ lt, asg, mem_asgUpTo]
  constructor
  · rintro ⟨j, hj, ja, eq⟩
    exact (letters_inj e hj hi eq) ▸ ja
  · intro h; exact ⟨i, hi, h, rfl⟩

/-! ### Soundness: `Pr_∅(e) → Val_prop(e)` -/

/-- For an arithmetic predicate the `Θ`-instances are instances of PA induction. -/
theorem thetaInduction_of_definable {P : V → Prop} (hP : Language.DefinablePred ℒₒᵣ P) :
    ThetaInduction P := by
  intro c d m B h0 hs k
  have key (k : V) : ∀ i < k, i < m → ∀ e < B+1, Entry c d i e → P e := by
    induction k using paInd
    · unfold Entry; arith_def
    case z => simp
    case step k ih =>
      have h := hs k ((thetaB_holds P c d m B k).mpr ih)
      exact (thetaB_holds P c d m B (k+1)).mp h
  exact (thetaB_holds P c d m B k).mpr (key k)

open TruthTable in
theorem satDef (v : V) : Language.DefinablePred ℒₒᵣ (Sat v) := by
  unfold Sat; arith_def

open TruthTable in
/-- Every internal Hilbert proof without premises concludes a sentence that is true
under every internal set of true letters. -/
theorem sat_of_hpr {f : V} (h : HPr 0 f) (v : V) : Sat v f :=
  propRef_of_thetaInduction (P := Sat v)
    ⟨fun f _ => satNeg v f, fun f g _ _ => satAnd v f g⟩
    (thetaInduction_of_definable (satDef v)) (by simp) h

theorem valProp_of_hpr {e : V} (h : HPr 0 e) : ValProp e := fun _ _ => sat_of_hpr h _

/-! ### Fixed derivations for Kalmár's lemma

Each is a fixed number of scheme instances and modus ponens steps of the round-2
calculus, instantiated by arbitrary sentence codes. -/

section derivations
open Derived
variable {Γ : V}

/-- `p → ¬¬p`, from Rosser's third scheme and two instances of `nonContradiction`. -/
theorem dni (p : V) (sp : Sent p) : HPr Γ (Code.imp p (Code.neg (Code.neg p))) := by
  have s1 : Sent (Code.neg p) := Code.sentNeg _ sp
  have s2 : Sent (Code.neg (Code.neg p)) := Code.sentNeg _ s1
  have s3 : Sent (Code.neg (Code.neg (Code.neg p))) := Code.sentNeg _ s2
  exact HPr.mp (HPr.mp (rosser3 _ _ _ s3 s1 sp) (nonContradiction _ s2)) (nonContradiction _ sp)

/-- Excluded middle `X ∨ ¬X`; its code is the code of `¬X → ¬X`. -/
theorem em (x : V) (sx : Sent x) : HPr Γ (Code.or x (Code.neg x)) :=
  HRules.identity (Code.neg x) (Code.sentNeg _ sx)

/-- Case split: from `(g ∧ X) → e` and `(g ∧ ¬X) → e`, infer `g → e`. -/
theorem caseSplit {g x e : V} (h1 : HPr Γ (Code.imp (Code.and g x) e))
    (h2 : HPr Γ (Code.imp (Code.and g (Code.neg x)) e))
    (sg : Sent g) (sx : Sent x) (se : Sent e) : HPr Γ (Code.imp g e) := by
  have sn : Sent (Code.neg x) := Code.sentNeg _ sx
  have so : Sent (Code.or x (Code.neg x)) := sentImp' sn sn
  have c : HPr Γ (Code.imp (Code.and g (Code.or x (Code.neg x))) e) :=
    HRules.orCases g e x (Code.neg x) h1 h2 sg se sx sn
  have d : HPr Γ (Code.imp g (Code.and g (Code.or x (Code.neg x)))) :=
    pair (HRules.identity g sg) (kRule g (em x sx) so sg) sg sg so
  exact HRules.trans _ _ _ d c sg (Code.sentAnd _ _ sg so) se

/-- From `(g ∧ X) → z` and `g → ¬z`, infer `g → ¬X`. -/
theorem refute {g x z : V} (h0 : HPr Γ (Code.imp (Code.and g x) z))
    (h1 : HPr Γ (Code.imp g (Code.neg z))) (sg : Sent g) (sx : Sent x) (sz : Sent z) :
    HPr Γ (Code.imp g (Code.neg x)) := by
  have sn : Sent (Code.neg x) := Code.sentNeg _ sx
  exact caseSplit (HRules.impossible g x z (Code.neg x) h0 h1 sg sx sz sn)
    (HRules.projRight g (Code.neg x) sg sn) sg sx sn

/-- From `g → ¬p`, infer `g → ¬(p ∧ q)`. -/
theorem negAndLeft {g p : V} (q : V) (h : HPr Γ (Code.imp g (Code.neg p)))
    (sg : Sent g) (sp : Sent p) (sq : Sent q) : HPr Γ (Code.imp g (Code.neg (Code.and p q))) := by
  have spq : Sent (Code.and p q) := Code.sentAnd _ _ sp sq
  exact refute (HRules.trans _ _ _ (HRules.projRight g _ sg spq) (HRules.projLeft p q sp sq)
    (Code.sentAnd _ _ sg spq) spq sp) h sg spq sp

/-- From `g → ¬q`, infer `g → ¬(p ∧ q)`. -/
theorem negAndRight {g q : V} (p : V) (h : HPr Γ (Code.imp g (Code.neg q)))
    (sg : Sent g) (sp : Sent p) (sq : Sent q) : HPr Γ (Code.imp g (Code.neg (Code.and p q))) := by
  have spq : Sent (Code.and p q) := Code.sentAnd _ _ sp sq
  exact refute (HRules.trans _ _ _ (HRules.projRight g _ sg spq) (HRules.projRight p q sp sq)
    (Code.sentAnd _ _ sg spq) spq sq) h sg spq sq

/-- From `g → p`, infer `g → ¬¬p`. -/
theorem negNeg {g p : V} (h : HPr Γ (Code.imp g p)) (sg : Sent g) (sp : Sent p) :
    HPr Γ (Code.imp g (Code.neg (Code.neg p))) :=
  HRules.trans _ _ _ h (dni p sp) sg sp (Code.sentNeg _ (Code.sentNeg _ sp))

/-- The sentence `⊤ = ¬(¬(0=0) ∧ (0=0))`; the code of `0=0` is `0`. -/
noncomputable def top : V := Code.neg (Code.and (Code.neg 0) 0)

theorem sent_top : Sent (top : V) := Code.sentNeg _ (Code.sentAnd _ _ (Code.sentNeg _ sent_zero) sent_zero)

theorem hpr_top : HPr Γ (top : V) := nonContradiction 0 sent_zero

end derivations

/-! ### Guards: conjunctions of signed letters -/

/-- Step: with parameter `⟪L, a⟫`, conjoin `L_k` or `¬L_k` according to bit `k` of `a`. -/
def guardStep : Program :=
  conj acc (condEq (ins k (snd par)) (snd par) (entry (fst par) k) (neg (entry (fst par) k)))

/-- Input `⟪n, ⟪L, a⟫⟫`. Base `⊤`. -/
def guardProg : Program := recN (neg (conj (neg zero) zero)) guardStep

/-- `guard n L a = ⊤ ∧ s₀ ∧ … ∧ s_{n-1}` (left nested), with `s_i = L_i` if bit `i`
of `a` is set and `s_i = ¬L_i` otherwise. -/
noncomputable def guard (n L a : V) : V := guardProg.eval ⟪n, ⟪L, a⟫⟫

@[simp] theorem guard_zero (L a : V) : guard 0 L a = top := by
  simp [guard, guardProg, top, Code.interp_neg, Code.interp_conj]

theorem guard_succ_mem {n a : V} (L : V) (h : n ∈ a) :
    guard (n+1) L a = Code.and (guard n L a) (nth L n) := by
  unfold guard guardProg; rw [eval_rec_succ]
  simp [guardStep, k, acc, par, insert_eq_self_of_mem h]

theorem guard_succ_not {n a : V} (L : V) (h : n ∉ a) :
    guard (n+1) L a = Code.and (guard n L a) (Code.neg (nth L n)) := by
  have ne : insert n a ≠ a := fun e => h ((insert_eq_self_iff n a).mp e)
  unfold guard guardProg; rw [eval_rec_succ]
  simp [guardStep, k, acc, par, ne]

instance guardDef : Language.DefinableFunction₃ ℒₒᵣ (guard (V := V)) := by
  unfold guard; arith_def

/-- The guard depends only on the bits below `n`. -/
theorem guard_congr (L a a' n : V) :
    (∀ i < n, i ∈ a ↔ i ∈ a') → guard n L a = guard n L a' := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    intro h
    have h' : ∀ i < n, i ∈ a ↔ i ∈ a' := fun i hi => h i (lt_succ_iff_le.mpr hi.le)
    by_cases m : n ∈ a
    · rw [guard_succ_mem L m, guard_succ_mem L ((h n (by simp)).mp m), ih h']
    · rw [guard_succ_not L m, guard_succ_not L (fun m' => m ((h n (by simp)).mpr m')), ih h']

/-- Guards over sentence letters are sentences. -/
theorem sent_guard (L a : V) (hL : ∀ i < len L, Sent (nth L i)) :
    ∀ n ≤ len L, Sent (guard n L a) := by
  intro n
  induction n using paInd
  · unfold Sent; arith_def
  case z => intro _; simpa using sent_top
  case step n ih =>
    intro hn
    have hl : n < len L := lt_of_lt_of_le (by simp) hn
    have sg := ih (le_of_lt hl)
    by_cases m : n ∈ a
    · rw [guard_succ_mem L m]; exact Code.sentAnd _ _ sg (hL n hl)
    · rw [guard_succ_not L m]; exact Code.sentAnd _ _ sg (Code.sentNeg _ (hL n hl))

/-- Projection of a signed letter out of a guard. -/
theorem guard_proj (L a : V) (hL : ∀ i < len L, Sent (nth L i)) :
    ∀ n ≤ len L, ∀ i < n,
      (i ∈ a → HPr (0 : V) (Code.imp (guard n L a) (nth L i))) ∧
      (i ∉ a → HPr (0 : V) (Code.imp (guard n L a) (Code.neg (nth L i)))) := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    intro hn i hi
    have hl : n < len L := lt_of_lt_of_le (by simp) hn
    have sg := sent_guard L a hL n (le_of_lt hl)
    have si := hL i (lt_of_lt_of_le hi hn)
    have sni := Code.sentNeg _ si
    by_cases m : n ∈ a
    · rw [guard_succ_mem L m]
      have sl := hL n hl
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
      · obtain ⟨h1, h2⟩ := ih (le_of_lt hl) i l
        exact ⟨fun ia => HRules.trans _ _ _ (HRules.projLeft _ _ sg sl) (h1 ia)
            (Code.sentAnd _ _ sg sl) sg si,
          fun ia => HRules.trans _ _ _ (HRules.projLeft _ _ sg sl) (h2 ia)
            (Code.sentAnd _ _ sg sl) sg sni⟩
      · exact ⟨fun _ => HRules.projRight _ _ sg sl, fun ia => absurd m ia⟩
    · rw [guard_succ_not L m]
      have sl := Code.sentNeg _ (hL n hl)
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with l | rfl
      · obtain ⟨h1, h2⟩ := ih (le_of_lt hl) i l
        exact ⟨fun ia => HRules.trans _ _ _ (HRules.projLeft _ _ sg sl) (h1 ia)
            (Code.sentAnd _ _ sg sl) sg si,
          fun ia => HRules.trans _ _ _ (HRules.projLeft _ _ sg sl) (h2 ia)
            (Code.sentAnd _ _ sg sl) sg sni⟩
      · exact ⟨fun ia => absurd ia m, fun _ => HRules.projRight _ _ sg sl⟩

/-! ### Kalmár's lemma and the elimination of letters -/

theorem isLetter_eqn (t u : V) : IsLetter (Code.eqn t u) := by
  have m : (Code.eqn t u) % 4 = 0 := by simp [Code.eqn]
  simp [IsLetter, m]

theorem isLetter_allQ (y p : V) : IsLetter (Code.allQ y p) := by
  have m : (Code.allQ y p) % 4 = 3 := by simpa [Code.allQ] using Code.tag_mod ⟪y, p⟫ 3 (by decide)
  simp only [IsLetter, m]; constructor <;> exact_mod_cast (by decide)

open TruthTable in
/-- Kalmár's lemma inside PA. Fix `e` and an assignment `a`, with `v` its set of true
letters and `G` its guard over all `r` letters of `e`. Every sentence `φ` whose letters
are letters of `e` has an internal proof of `G → φ` if `φ` is true under `a`, and of
`G → ¬φ` otherwise. Strong PA induction on the code `φ`; `φ` may be nonstandard. -/
theorem kalmar {e : V} (se : Sent e) (a v G : V) (hv : v = asg e a)
    (hG : G = guard (len (letters e)) (letters e) a) :
    ∀ φ, Sent φ → (∀ x, Occ x φ → Occ x e) →
      (Sat v φ → HPr (0 : V) (Code.imp G φ)) ∧
      (¬ Sat v φ → HPr (0 : V) (Code.imp G (Code.neg φ))) := by
  have hL : ∀ i < len (letters e), Sent (nth (letters e) i) :=
    fun i hi => (occ_props e _ (letters_occ e hi)).2.2 se
  have sG : Sent G := hG ▸ sent_guard (letters e) a hL _ le_rfl
  have proj := guard_proj (letters e) a hL _ le_rfl
  apply paStrong (P := fun φ : V => Sent φ → (∀ x, Occ x φ → Occ x e) →
      (Sat v φ → HPr (0 : V) (Code.imp G φ)) ∧
      (¬ Sat v φ → HPr (0 : V) (Code.imp G (Code.neg φ))))
  · unfold Sent Sat; arith_def
  intro φ ih sφ occφ
  by_cases hl : IsLetter φ
  · -- a letter of `e`: project its signed copy out of the guard
    have oe : Occ φ e := occφ φ ((occ_isLetter hl).mpr rfl)
    obtain ⟨i, hi, eq⟩ := (occ_iff_mem_letters e φ).mp oe
    subst eq
    rw [hv, sat_letter e a hi, hG]
    exact proj i hi
  rcases Code.formulaCases φ with ⟨t, u, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨y, p, rfl⟩
  · exact absurd (isLetter_eqn t u) hl
  · have sp := (sent_neg_iff p).mp sφ
    have lt : p < Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
    obtain ⟨i1, i2⟩ := ih p lt sp (fun x h => occφ x ((occ_neg x p).mpr h))
    rw [satNeg]
    exact ⟨i2, fun h => negNeg (i1 (not_not.mp h)) sG sp⟩
  · obtain ⟨sp, sq⟩ := (sent_and_iff p q).mp sφ
    have l := Code.tag_lt ⟪p, q⟫ 2 (by decide)
    have lp : p < Code.and p q := (le_pair_left _ _).trans_lt l
    have lq : q < Code.and p q := (le_pair_right _ _).trans_lt l
    obtain ⟨p1, p2⟩ := ih p lp sp (fun x h => occφ x ((occ_and x p q).mpr (Or.inl h)))
    obtain ⟨q1, q2⟩ := ih q lq sq (fun x h => occφ x ((occ_and x p q).mpr (Or.inr h)))
    rw [satAnd]
    refine ⟨fun h => Derived.pair (p1 h.1) (q1 h.2) sG sp sq, fun h => ?_⟩
    by_cases a1 : Sat v p
    · exact negAndRight p (q2 (fun a2 => h ⟨a1, a2⟩)) sG sp sq
    · exact negAndLeft q (p2 a1) sG sp sq
  · exact absurd (isLetter_allQ y p) hl

open TruthTable in
/-- One row of the truth table: a true row yields an internal proof of `G(a) → e`. -/
theorem row {e : V} (se : Sent e) (a : V) (h : Sat (asg e a) e) :
    HPr (0 : V) (Code.imp (guard (len (letters e)) (letters e) a) e) :=
  (kalmar se a _ _ rfl rfl e se (fun _ h => h)).1 h

/-- Completeness inside PA: `Val_prop(e) → Pr_∅(e)`. The rows are combined by a PA
induction on the number `j` of eliminated letters: for `k + j = r` and every `b < 2^k`,
there is an internal proof of `G_k(b) → e`. -/
theorem hpr_of_valProp {e : V} (se : Sent e) (val : ValProp e) : HPr (0 : V) e := by
  have hL : ∀ i < len (letters e), Sent (nth (letters e) i) :=
    fun i hi => (occ_props e _ (letters_occ e hi)).2.2 se
  have claim : ∀ j k : V, k + j = len (letters e) →
      ∀ b < Exp.exp k, HPr (0 : V) (Code.imp (guard k (letters e) b) e) := by
    intro j
    induction j using paInd
    · arith_def
    case z =>
      intro k hk b hb
      simp only [add_zero] at hk
      subst hk
      exact row se b (val b hb)
    case step j ih =>
      intro k hk b hb
      have hk' : (k + 1) + j = len (letters e) := by rw [← hk, add_assoc, add_comm 1 j]
      have kr : k < len (letters e) := by
        rw [← hk]; exact lt_add_of_pos_right k (add_pos_of_nonneg_of_pos (zero_le j) one_pos)
      have nk : k ∉ b := not_mem_of_lt_exp hb
      have b1 : b < Exp.exp (k + 1) := lt_trans hb (exp_monotone.mpr (by simp))
      have b2 : insert k b < Exp.exp (k + 1) := by
        apply lt_exp_iff.mpr
        intro i hi
        rcases mem_bitInsert_iff.mp hi with rfl | h
        · simp
        · exact lt_trans (lt_exp_iff.mp hb i h) (by simp)
      have e1 := ih (k + 1) hk' b b1
      have e2 := ih (k + 1) hk' (insert k b) b2
      rw [guard_succ_not _ nk] at e1
      have same : guard k (letters e) (insert k b) = guard k (letters e) b := by
        apply guard_congr
        intro i hi
        rw [mem_bitInsert_iff]
        exact ⟨fun h => h.resolve_left (ne_of_lt hi), Or.inr⟩
      rw [guard_succ_mem _ (mem_insert k b), same] at e2
      exact caseSplit e2 e1 (sent_guard _ b hL k kr.le) (hL k kr) se
  have h := claim (len (letters e)) 0 (zero_add _) 0 (by simp)
  rw [guard_zero] at h
  exact HPr.mp h hpr_top

/-! ### Appendix B in every model of PA, and as a theorem of PA -/

/-- Appendix B in an arbitrary model of PA: for a sentence code `e`,
`Val_prop(e) ↔ Pr^prop_∅(e)`. -/
theorem appendixB {e : V} (se : Sent e) : ValProp e ↔ HPr (0 : V) e :=
  ⟨hpr_of_valProp se, valProp_of_hpr⟩

open TruthTable in
/-- The three internal notions agree on sentence codes: validity under the `2^r`
assignments, provability without premises, and truth under every internal set of
true letters (the round-1 tautology predicate `∀ v, Sat v e`). -/
theorem valProp_iff_sat_all {e : V} (se : Sent e) : ValProp e ↔ ∀ v : V, Sat v e :=
  ⟨fun h v => sat_of_hpr (hpr_of_valProp se h) v, fun h _ _ => h _⟩

/-- Input `e`: the letter list of `e`. -/
def lettersOf : Program := call lettersProg (pair (plus arg one) arg)
/-- Input `⟪e, a⟫`: the value of `Sat (asg e a) e` as `0`/`1`. -/
def satAsgProg : Program :=
  call TruthTable.evalProg
    (pair (call asgProg (pair (length (call lettersOf (fst arg)))
      (pair (call lettersOf (fst arg)) (snd arg)))) (fst arg))

theorem eval_lettersOf (e : V) : lettersOf.eval e = letters e := by
  simp [lettersOf, letters, lettersUpTo]

theorem eval_satAsgProg (e a : V) :
    satAsgProg.eval ⟪e, a⟫ = 1 ↔ TruthTable.Sat (asg e a) e := by
  simp [satAsgProg, eval_lettersOf, asg, asgUpTo, TruthTable.Sat]

/-- The formula `Val_prop(e)`. -/
def valPropDef : Semisentence ℒₒᵣ 1 :=
  “e. ∀ r x, !(Program.length lettersOf).graph r e → !expDef x r →
    ∀ a < x, !(binaryApp satAsgProg) 1 e a”

@[simp] theorem eval_valPropDef (v : Fin 1 → V) :
    Semiformula.Evalbm V v valPropDef ↔ ValProp (v 0) := by
  simp [valPropDef, ValProp, (Program.impl (V := V) (Program.length lettersOf)).spec.iff,
    eval_lettersOf, eq_comm (a := (1 : V)), eval_satAsgProg]

/-- Appendix B: `PA ⊢ ∀e (Sent(e) → (Val_prop(e) ↔ ∃p Proof_∅(p, e)))`. -/
def appendixBSentence : Sentence ℒₒᵣ :=
  “∀ e, !sentenceDef e → (!valPropDef e ↔ ∃ p, !hproofDef 0 p e)”

theorem paAppendixB : 𝗣𝗔 ⊢ appendixBSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M inst h
  simp [appendixBSentence, models_iff]
  intro e se
  exact appendixB (V := M) se

end PropSnd.Hilbert.Complete
