import PropSnd.Hilbert.Calculus

/-!
# Round 2 (G1): closure properties and derived rules of the Hilbert calculus

All statements hold in an arbitrary model `V` of PA and concern internal
proofs. Concatenation copies proof vectors verbatim and shifts modus-ponens
references, as in the original `LK.lean`. Every rule in `HRules` has the same
signature as the corresponding LK rule `PropSnd.Arithmetic.Rules.*`, with `HPr Γ`
in place of `Pr`. Each one is derived exactly as `PropSnd.Sequent.Rules.*` derives
it: one axiom instance of a fixed scheme, followed by modus ponens.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code (Sent)

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-! ### Concatenation of internal proofs -/

theorem appendPart_left (p s n i : V) (hi : i < len p) :
    nth (appendPart p s n) i = nth p i := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    rw [append_succ, concat_nth_lt _ _ (by simpa using lt_of_lt_of_le hi (le_self_add : len p ≤ len p + n))]
    exact ih

theorem appendPart_right (p s n i : V) (hi : i < n) :
    nth (appendPart p s n) (len p + i) = nth s i := by
  induction n using paInd
  · arith_def
  case z => simp at hi
  case step n ih =>
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with lt | rfl
    · rw [append_succ, concat_nth_lt _ _ (by simpa using lt)]
      exact ih lt
    · rw [append_succ, concat_nth_len' _ _ (len_append p s i)]

/-- A justification only reads the lines before the current one. -/
theorem justified_mono {Γ p q i a : V} (h : ∀ j < i, nth q j = nth p j) :
    Justified Γ p i a → Justified Γ q i a := by
  rintro (ax | pr | ⟨j, hj, l, hl, e⟩)
  · exact Or.inl ax
  · exact Or.inr (Or.inl pr)
  · exact Or.inr (Or.inr ⟨j, hj, l, hl, by rw [h l hl, h j hj, e]⟩)

/-- A justification is preserved when the earlier lines are moved by an offset. -/
theorem justified_shift {Γ s q k i a : V} (h : ∀ j < i, nth q (k + j) = nth s j) :
    Justified Γ s i a → Justified Γ q (k + i) a := by
  rintro (ax | pr | ⟨j, hj, l, hl, e⟩)
  · exact Or.inl ax
  · exact Or.inr (Or.inl pr)
  · exact Or.inr (Or.inr ⟨k + j, by simpa using hj, k + l, by simpa using hl,
      by rw [h l hl, h j hj, e]⟩)

theorem hvalid_zero (Γ : V) : HValid Γ 0 := by
  intro i hi; simp at hi

theorem hvalid_snoc {Γ p a : V} (h : HValid Γ p) (sa : Sent a)
    (ja : Justified Γ p (len p) a) : HValid Γ (concat p a) := by
  intro i hi
  rw [len_concat, lt_succ_iff_le] at hi
  have early : ∀ j < i, nth (concat p a) j = nth p j :=
    fun j hj => concat_nth_lt _ _ (lt_of_lt_of_le hj hi)
  rcases lt_or_eq_of_le hi with lt | rfl
  · rw [concat_nth_lt _ _ lt]
    exact ⟨(h i lt).1, justified_mono early (h i lt).2⟩
  · rw [concat_nth_len]
    exact ⟨sa, justified_mono early ja⟩

theorem hvalid_append {Γ p s : V} (hp : HValid Γ p) (hs : HValid Γ s) :
    HValid Γ (appendPart p s (len s)) := by
  intro i hi
  rw [len_append] at hi
  rcases lt_or_ge i (len p) with lt | le
  · rw [appendPart_left _ _ _ _ lt]
    exact ⟨(hp i lt).1, justified_mono (fun j hj => appendPart_left _ _ _ _ (hj.trans lt)) (hp i lt).2⟩
  · let j := i - len p
    have e : len p + j = i := by simp [j, add_tsub_cancel_of_le le]
    have hj : j < len s := by simpa [← e] using hi
    rw [← e, appendPart_right _ _ _ _ hj]
    exact ⟨(hs j hj).1, justified_shift (fun k hk => appendPart_right _ _ _ _ (hk.trans hj)) (hs j hj).2⟩

/-- Proofs of finitely many (externally listed) formulas can be merged into one
valid internal proof that contains each of them as a line. -/
theorem hgather {Γ : V} (xs : List V) (h : ∀ x ∈ xs, HPr Γ x) :
    ∃ p, HValid Γ p ∧ ∀ x ∈ xs, ∃ j < len p, nth p j = x := by
  induction xs with
  | nil => exact ⟨0, hvalid_zero Γ, by simp⟩
  | cons x xs ih =>
    obtain ⟨p, hp, i, li, ei⟩ := h x (by simp)
    obtain ⟨s, hs, rest⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨appendPart p s (len s), hvalid_append hp hs, ?_⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · have hi : i < len p := by simp [li]
      exact ⟨i, by simpa using lt_of_lt_of_le hi (le_self_add : len p ≤ len p + len s),
        (appendPart_left _ _ _ _ hi).trans ei⟩
    · obtain ⟨j, hj, e⟩ := rest q mem
      exact ⟨len p + j, by simpa using hj, (appendPart_right _ _ _ _ hj).trans e⟩

/-! ### Closure of provability -/

theorem HPr.sent {Γ a : V} (h : HPr Γ a) : Sent a := by
  obtain ⟨p, hp, i, li, rfl⟩ := h
  exact (hp i (by simp [li])).1

/-- Appending one justified sentence to a valid proof. -/
theorem HPr.of_valid {Γ p a : V} (hp : HValid Γ p) (sa : Sent a)
    (ja : Justified Γ p (len p) a) : HPr Γ a :=
  ⟨concat p a, hvalid_snoc hp sa ja, len p, len_concat _ _, concat_nth_len _ _⟩

theorem HPr.axiom {Γ a : V} (ha : IsAxiom a) (sa : Sent a) : HPr Γ a :=
  HPr.of_valid (hvalid_zero Γ) sa (Or.inl ha)

theorem HPr.premise {Γ j : V} (hj : j < len Γ) (s : Sent (nth Γ j)) : HPr Γ (nth Γ j) :=
  HPr.of_valid (hvalid_zero Γ) s (Or.inr (Or.inl ⟨j, hj, rfl⟩))

/-- Modus ponens. -/
theorem HPr.mp {Γ a b : V} (hab : HPr Γ (Code.imp a b)) (ha : HPr Γ a) : HPr Γ b := by
  have sb : Sent b := ((sent_imp_iff a b).mp hab.sent).2
  obtain ⟨p, hp, all⟩ := hgather [Code.imp a b, a] (by simpa using And.intro hab ha)
  obtain ⟨l, hl, el⟩ := all (Code.imp a b) (by simp)
  obtain ⟨j, hj, ej⟩ := all a (by simp)
  exact HPr.of_valid hp sb (Or.inr (Or.inr ⟨j, hj, l, hl, by rw [el, ej]⟩))

/-- Every instance of an axiom scheme with legal parameters is provable. -/
theorem HPr.scheme {Γ : V} {s : Scheme} (hs : s ∈ Scheme.all) (r : Fin 4 → V)
    (hr : ∀ i, Sent (r i)) : HPr Γ (s.inst Code.conn r) := by
  apply HPr.axiom _ (sent_inst s r hr)
  exact ⟨s, hs, tuple r, by rw [Scheme.prog_eval, comp_tuple]⟩

/-- Fill the unused parameter positions with `0`, the code of `0=0`. -/
theorem sent_params {a b c d : V} (sa : Sent a) (sb : Sent b) (sc : Sent c) (sd : Sent d) :
    ∀ i, Sent ((![a, b, c, d] : Fin 4 → V) i) := by
  intro i
  match i with
  | ⟨0, _⟩ => exact sa
  | ⟨1, _⟩ => exact sb
  | ⟨2, _⟩ => exact sc
  | ⟨3, _⟩ => exact sd

theorem sent_zero : Sent (0 : V) := by
  rw [← Code.zeroEq_code]; exact Code.sentZeroEq

/-! ### Derived rules (same signatures as `PropSnd.Arithmetic.Rules`) -/

namespace HRules
open Code

variable {Γ : V}

macro "scheme_mem" : tactic => `(tactic| simp [Scheme.all, Scheme.base, Scheme.convenient])

theorem identity (p : V)
    (sp : Sent p := by sentence_code)
    : HPr Γ (Code.imp p p) :=
  HPr.scheme (s := Scheme.identity) (by scheme_mem) ![p, 0, 0, 0]
    (sent_params sp sent_zero sent_zero sent_zero)

theorem reflexive (p : V)
    (sp : Sent p := by sentence_code)
    : HPr Γ (Code.iffCode p p) :=
  HPr.scheme (s := Scheme.reflexive) (by scheme_mem) ![p, 0, 0, 0]
    (sent_params sp sent_zero sent_zero sent_zero)

theorem conjoin (p q : V)
    (h0 : HPr Γ p)
    (h1 : HPr Γ q)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HPr Γ (Code.and p q) :=
  HPr.mp (HPr.mp (HPr.scheme (s := Scheme.conjoin) (by scheme_mem) ![p, q, 0, 0]
    (sent_params sp sq sent_zero sent_zero)) h0) h1

theorem projLeft (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HPr Γ (Code.imp (Code.and p q) p) :=
  HPr.scheme (s := Scheme.rosser₂) (by scheme_mem) ![p, q, 0, 0]
    (sent_params sp sq sent_zero sent_zero)

theorem projRight (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HPr Γ (Code.imp (Code.and p q) q) :=
  HPr.scheme (s := Scheme.projRight) (by scheme_mem) ![p, q, 0, 0]
    (sent_params sp sq sent_zero sent_zero)

theorem injLeft (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HPr Γ (Code.imp p (Code.or p q)) :=
  HPr.scheme (s := Scheme.injLeft) (by scheme_mem) ![p, q, 0, 0]
    (sent_params sp sq sent_zero sent_zero)

theorem injRight (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HPr Γ (Code.imp q (Code.or p q)) :=
  HPr.scheme (s := Scheme.injRight) (by scheme_mem) ![p, q, 0, 0]
    (sent_params sp sq sent_zero sent_zero)

theorem trans (p q r : V)
    (h0 : HPr Γ (Code.imp p q))
    (h1 : HPr Γ (Code.imp q r))
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    (sr : Sent r := by sentence_code)
    : HPr Γ (Code.imp p r) :=
  HPr.mp (HPr.mp (HPr.scheme (s := Scheme.trans) (by scheme_mem) ![p, q, r, 0]
    (sent_params sp sq sr sent_zero)) h0) h1

theorem start (e g p : V)
    (h0 : HPr Γ (Code.imp e p))
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    : HPr Γ (Code.imp (Code.and e g) p) :=
  HPr.mp (HPr.scheme (s := Scheme.start) (by scheme_mem) ![e, g, p, 0]
    (sent_params se sg sp sent_zero)) h0

theorem edgeFwd (g p r : V)
    (h0 : HPr Γ (Code.imp g p))
    (h1 : HPr Γ (Code.imp g (Code.iffCode p r)))
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sr : Sent r := by sentence_code)
    : HPr Γ (Code.imp g r) :=
  HPr.mp (HPr.mp (HPr.scheme (s := Scheme.edgeFwd) (by scheme_mem) ![g, p, r, 0]
    (sent_params sg sp sr sent_zero)) h0) h1

theorem edgeBack (g p r : V)
    (h0 : HPr Γ (Code.imp g r))
    (h1 : HPr Γ (Code.imp g (Code.iffCode p r)))
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sr : Sent r := by sentence_code)
    : HPr Γ (Code.imp g p) :=
  HPr.mp (HPr.mp (HPr.scheme (s := Scheme.edgeBack) (by scheme_mem) ![g, p, r, 0]
    (sent_params sg sp sr sent_zero)) h0) h1

theorem impossible (e g z v : V)
    (h0 : HPr Γ (Code.imp (Code.and e g) z))
    (h1 : HPr Γ (Code.imp e (Code.neg z)))
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sz : Sent z := by sentence_code)
    (sv : Sent v := by sentence_code)
    : HPr Γ (Code.imp (Code.and e g) v) :=
  HPr.mp (HPr.mp (HPr.scheme (s := Scheme.impossible) (by scheme_mem) ![e, g, z, v]
    (sent_params se sg sz sv)) h0) h1

theorem rowGood (e g p : V)
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    : HPr Γ (Code.imp (Code.and e (Code.and g p)) p) :=
  HPr.scheme (s := Scheme.rowGood) (by scheme_mem) ![e, g, p, 0]
    (sent_params se sg sp sent_zero)

theorem rowBad (e g p v : V)
    (h0 : HPr Γ (Code.imp (Code.and e g) v))
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sv : Sent v := by sentence_code)
    : HPr Γ (Code.imp (Code.and e (Code.and g p)) v) :=
  HPr.mp (HPr.scheme (s := Scheme.rowBad) (by scheme_mem) ![e, g, p, v]
    (sent_params se sg sp sv)) h0

theorem orCases (g e p q : V)
    (h0 : HPr Γ (Code.imp (Code.and g p) e))
    (h1 : HPr Γ (Code.imp (Code.and g q) e))
    (sg : Sent g := by sentence_code)
    (se : Sent e := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : HPr Γ (Code.imp (Code.and g (Code.or p q)) e) :=
  HPr.mp (HPr.mp (HPr.scheme (s := Scheme.orCases) (by scheme_mem) ![g, e, p, q]
    (sent_params sg se sp sq)) h0) h1

theorem attach (p f : V)
    (h0 : HPr Γ p)
    (sp : Sent p := by sentence_code)
    (sf : Sent f := by sentence_code)
    : HPr Γ (Code.imp f (Code.and p f)) :=
  HPr.mp (HPr.scheme (s := Scheme.conjoin) (by scheme_mem) ![p, f, 0, 0]
    (sent_params sp sf sent_zero sent_zero)) h0

theorem finish (g c p : V)
    (h0 : HPr Γ (Code.imp (Code.and g c) p))
    (h1 : HPr Γ (Code.imp p c))
    (sg : Sent g := by sentence_code)
    (sc : Sent c := by sentence_code)
    (sp : Sent p := by sentence_code)
    : HPr Γ (Code.imp g (Code.iffCode c p)) :=
  HPr.mp (HPr.mp (HPr.scheme (s := Scheme.finish) (by scheme_mem) ![g, c, p, 0]
    (sent_params sg sc sp sent_zero)) h0) h1

end HRules
end PropSnd.Hilbert
