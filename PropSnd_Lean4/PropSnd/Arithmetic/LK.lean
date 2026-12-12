import PropSnd.Arithmetic.Induction
import PropSnd.Frege

/-! Ordinary two-sided classical propositional LK in PA. A proof is a vector
of sequents. A sequent is a pair of finite sets. The order of the vector is
the reference order. Identity is the only initial sequent. -/
namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Program
open Sequent

structure Rule where
  conclusion : Program
  premises : List Program

/-- A rule instance takes four numeric parameters L,R,A,B. -/
def lkRules : List Rule :=
  let L := arg.fst
  let R := arg.snd.fst
  let A := arg.snd.snd.fst
  let B := arg.snd.snd.snd
  let seq := Program.pair
  let ins := Program.ins
  [⟨seq (ins A zero) (ins A zero), []⟩,
   ⟨seq (ins A L) R, [seq L R]⟩,
   ⟨seq L (ins A R), [seq L R]⟩,
   ⟨seq (ins (neg A) L) R, [seq L (ins A R)]⟩,
   ⟨seq L (ins (neg A) R), [seq (ins A L) R]⟩,
   ⟨seq (ins (conj A B) L) R, [seq (ins A (ins B L)) R]⟩,
   ⟨seq L (ins (conj A B) R), [seq L (ins A R), seq L (ins B R)]⟩,
   ⟨seq L R, [seq (ins A L) R, seq L (ins A R)]⟩]

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def Before (p i q : V) := ∃ j < i, nth p j = q

def Step (E : V → Prop) (q : V) := ∃ r ∈ lkRules, ∃ t : V,
  q = r.conclusion.eval t ∧ ∀ f ∈ r.premises, E (f.eval t)

/-- Legal is instantiated with an arithmetic definition of closed sentence.
Every formula in every line, including a cut formula, must be legal. -/
def Healthy (Legal : V → Prop) (q : V) :=
  ∀ x : V, x ∈ π₁ q ∨ x ∈ π₂ q → Legal x

def Valid (Legal : V → Prop) (p : V) :=
  ∀ i < len p, Healthy Legal (nth p i) ∧ Step (Before p i) (nth p i)

def Ends (p q : V) := ∃ i : V, len p = i+1 ∧ nth p i = q

def Derives (Legal : V → Prop) (q : V) := ∃ p, Valid Legal p ∧ Ends p q

private theorem step_mono {E F : V → Prop} {q} (h : ∀ x, E x → F x) :
    Step E q → Step F q := by
  rintro ⟨r, hr, t, eq, prem⟩
  exact ⟨r, hr, t, eq, fun f hf => h _ (prem f hf)⟩

private theorem ends_before {p q : V} (h : Ends p q) : Before p (len p) q := by
  obtain ⟨i, e, eq⟩ := h
  exact ⟨i, by simp [e], eq⟩

private theorem before_snoc {p i q : V} (hi : i ≤ len p) (v : V)
    (h : Before p i q) : Before (concat p v) i q := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨j, hj, concat_nth_lt p v (lt_of_lt_of_le hj hi)⟩

private theorem valid_snoc {Legal : V → Prop} {p q : V} (h : Valid Legal p)
    (health : Healthy Legal q) (step : Step (Before p (len p)) q) :
    Valid Legal (concat p q) := by
  intro i hi
  rw [len_concat, lt_succ_iff_le] at hi
  rcases lt_or_eq_of_le hi with lt | rfl
  · rw [concat_nth_lt _ _ lt]
    exact ⟨(h i lt).1, step_mono (fun _ => before_snoc lt.le q) (h i lt).2⟩
  · rw [concat_nth_len]
    exact ⟨health, step_mono (fun _ => before_snoc le_rfl q) step⟩

/-- Copy the two proof vectors verbatim. Earlier-line references in the
verifier are existential indices, so a witness in the second block is
shifted by the first block's length. -/
def appendProg : Program :=
  .recN (.fst .arg) (.snoc acc (.entry (.snd par) k))

noncomputable def appendPart (p s n : V) := appendProg.eval ⟪n,⟪p,s⟫⟫

@[simp] theorem append_zero (p s : V) : appendPart p s 0 = p := by
  unfold appendPart appendProg
  rw [eval_rec_zero]; simp

@[simp] theorem append_succ (p s n : V) :
    appendPart p s (n+1) = concat (appendPart p s n) (nth s n) := by
  unfold appendPart appendProg
  rw [eval_rec_succ]; simp [acc, par, k]

instance appendPartDef : Language.DefinableFunction₃ ℒₒᵣ (appendPart (V := V)) := by
  unfold appendPart; arith_def

@[simp] theorem len_append (p s n : V) : len (appendPart p s n) = len p + n := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => simp [ih, add_assoc]

private theorem append_left (p s n i : V) (hi : i < len p) :
    nth (appendPart p s n) i = nth p i := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    rw [append_succ, concat_nth_lt _ _ (by simpa using lt_of_lt_of_le hi (le_self_add : len p ≤ len p + n))]
    exact ih

private theorem append_right (p s n i : V) (hi : i < n) :
    nth (appendPart p s n) (len p+i) = nth s i := by
  induction n using paInd
  · arith_def
  case z => simp at hi
  case step n ih =>
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
    · rw [append_succ, concat_nth_lt _ _ (by simpa using lt)]
      exact ih lt
    · rw [append_succ, concat_nth_len' _ _ (len_append p s i)]

private theorem append_valid {L : V → Prop} {p s : V} (hp : Valid L p) (hs : Valid L s) :
    Valid L (appendPart p s (len s)) := by
  intro i hi
  rw [len_append] at hi
  rcases lt_or_ge i (len p) with lt | le
  · rw [append_left _ _ _ _ lt]
    refine ⟨(hp _ lt).1, step_mono ?_ (hp _ lt).2⟩
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j, hj, append_left _ _ _ _ (lt_trans hj lt)⟩
  · let j := i - len p
    have e : len p + j = i := by simp [j, add_tsub_cancel_of_le le]
    have hj : j < len s := by simpa [←e] using hi
    rw [←e, append_right _ _ _ _ hj]
    refine ⟨(hs _ hj).1, step_mono ?_ (hs _ hj).2⟩
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨len p+k, by simpa using hk, append_right _ _ _ _ (hk.trans hj)⟩

private theorem gather {L : V → Prop} (xs : List V) (h : ∀ x ∈ xs, Derives L x) :
    ∃ p, Valid L p ∧ ∀ x ∈ xs, Before p (len p) x := by
  induction xs with
  | nil => exact ⟨0, by intro i hi; simp at hi, by simp⟩
  | cons x xs ih =>
    obtain ⟨p,hp,last⟩ := h x (by simp)
    obtain ⟨s,hs,rest⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨appendPart p s (len s), append_valid hp hs, ?_⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨i,hi,eq⟩ := ends_before last
      exact ⟨i, by simpa using lt_of_lt_of_le hi (le_self_add : len p ≤ len p + len s),
        (append_left _ _ _ _ hi).trans eq⟩
    · obtain ⟨i,hi,eq⟩ := rest q mem
      exact ⟨len p+i, by simpa using hi, (append_right _ _ _ _ hi).trans eq⟩

theorem rule {L : V → Prop} (r : Rule) (hr : r ∈ lkRules) (t : V)
    (legal : Healthy L (r.conclusion.eval t))
    (prem : ∀ f ∈ r.premises, Derives L (f.eval t)) : Derives L (r.conclusion.eval t) := by
  obtain ⟨p, hp, all⟩ := gather (r.premises.map (fun f => f.eval t)) (by simpa using prem)
  exact ⟨concat p (r.conclusion.eval t), valid_snoc hp legal
    ⟨r, hr, t, rfl, fun f hf => all _ (List.mem_map.mpr ⟨f,hf,rfl⟩)⟩,
    len p, len_concat _ _, concat_nth_len _ _⟩

end PropSnd.Arithmetic
