import TruthLib.EAPaperTruthRead

/-! Fixed standard graph disquotation for source truth with literal term
witnesses. No induction on a nonstandard truth formula is used. -/
namespace TruthLib.EAPaperTruthDisquotation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.EAPaperTruthRead TruthLib.EAPaperRawCT TruthLib.EAFixedGraphWords
open TruthLib.EAFixedGraphDisquotation TruthLib.EAPaperInstanceGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- The arithmetic prerequisites for fixed-formula disquotation. In
particular all-equality compositionality after closing is not assumed:
the exact closed term codes and arithmetic value equations are enough. -/
structure ArithmeticClosing (closed : Bool) : Prop extends CloseEquations (V := V) closed where
  term_closed : ∀ (e : NameEnv (V := V) closed) s, TermWord s → ClosedWitness (close s e.1)
  term_eql : ∀ (e : NameEnv (V := V) closed) s t, TermWord s → TermWord t →
    close (EAFixedGraphWords.eql s t) e.1 = EAFixedGraphWords.eql (close s e.1) (close t e.1)
  valuation : RawTerms (fun s (e : NameEnv (V := V) closed) => value (close s e.1))
    (fun e x => value (name e x).1)
  all : ∀ (e : NameEnv (V := V) closed) (x : V) p, FormulaWord p →
    ∃ b, OneFree x b ∧ close (EAFixedGraphWords.all x p) e.1 = EAFixedGraphWords.all x b ∧
      ∀ a (ha : closed=true → ClosedWitness a),
        replaceName x b (witnessWord closed a) =
          close p (put e x ⟨witnessWord closed a,allowed_for_witnessWord closed (a := a) ha⟩).1

variable {closed : Bool} {T : V → Prop}

private theorem eql_read (ct : RawCT closed T) (c : ArithmeticClosing (V := V) closed)
    (e : NameEnv (V := V) closed) {s t : V} (hs : TermWord s) (ht : TermWord t) :
    T (close (eql s t) e.1) ↔ value (close s e.1) = value (close t e.1) := by
  rw [c.term_eql e s t hs ht]
  exact ct.atom _ _ (c.term_closed _ _ hs) (c.term_closed _ _ ht)

private theorem neg_read (ct : RawCT closed T) (c : ArithmeticClosing (V := V) closed)
    (e : NameEnv (V := V) closed) {p : V} (hp : FormulaWord p) :
    T (close (neg p) e.1) ↔ ¬T (close p e.1) := by
  rw [c.toCloseEquations.neg e ⟨p,hp⟩]
  exact ct.neg _ (close_sent hp e)

private theorem meet_read (ct : RawCT closed T) (c : ArithmeticClosing (V := V) closed)
    (e : NameEnv (V := V) closed) {p q : V} (hp : FormulaWord p) (hq : FormulaWord q) :
    T (close (meet p q) e.1) ↔ T (close p e.1) ∧ T (close q e.1) := by
  rw [c.toCloseEquations.meet e ⟨p,hp⟩ ⟨q,hq⟩]
  exact ct.conj _ _ (close_sent hp e) (close_sent hq e)

private theorem join_read (ct : RawCT closed T) (c : ArithmeticClosing (V := V) closed)
    (e : NameEnv (V := V) closed) {p q : V} (hp : FormulaWord p) (hq : FormulaWord q) :
    T (close (join p q) e.1) ↔ T (close p e.1) ∨ T (close q e.1) := by
  rw [c.toCloseEquations.join e ⟨p,hp⟩ ⟨q,hq⟩]
  exact ct.disj _ _ (close_sent hp e) (close_sent hq e)

private theorem ex_read (ct : RawCT closed T) (c : ArithmeticClosing (V := V) closed)
    (e : NameEnv (V := V) closed) (x : V) {p : V} (hp : FormulaWord p) :
    T (close (ex x p) e.1) ↔ ∃ w : Name (V := V) closed, T (close p (put e x w).1) := by
  exact (witnessRead ct c.toCloseEquations).ex e x ⟨p,hp⟩ |>.trans (by simp [EAPaperTruthRead.read])

private theorem all_read (ct : RawCT closed T) (c : ArithmeticClosing (V := V) closed)
    (e : NameEnv (V := V) closed) (x : V) {p : V} (hp : FormulaWord p) :
    T (close (all x p) e.1) ↔ ∀ w : Name (V := V) closed, T (close p (put e x w).1) := by
  obtain ⟨b,hb,hq,he⟩ := c.all e x p hp
  rw [hq]
  change T ((rawTarget closed).all x b) ↔ _
  rw [ct.all _ _ hb]
  constructor
  · intro h w
    cases closed
    · obtain ⟨a,ha⟩ := w.2.2.resolve_left (by decide)
      have hf : false=true → ClosedWitness a := by simp
      have hw : w = ⟨witnessWord false a,allowed_for_witnessWord false hf⟩ := Subtype.ext ha
      rw [hw,← he a hf]
      exact h a hf
    · have hw : w = ⟨witnessWord true w.1,allowed_for_witnessWord true (fun _ => w.2.1)⟩ := Subtype.ext rfl
      nth_rw 1 [hw]
      rw [← he w.1 (fun _ => w.2.1)]
      exact h w.1 (fun _ => w.2.1)
  · intro h a ha
    change T (replaceName x b (witnessWord closed a))
    rw [he a ha]
    exact h _

/-- Closing by actual allowed names gives the same one-node laws as
a dense value assignment, but with a possibly many-to-one witness map.
The binder laws above use literal substitution, not regularity. -/
theorem close_rawCS (ct : RawCT closed T) (c : ArithmeticClosing (V := V) closed) :
    RawCS (fun p (e : NameEnv (V := V) closed) => T (close p e.1))
      (fun s e => value (close s e.1)) put where
  eql _ _ e := eql_read ct c e
  neg _ e := neg_read ct c e
  meet _ _ e := meet_read ct c e
  join _ _ e := join_read ct c e
  ex x _ e := ex_read ct c e x
  all x _ e := all_read ct c e x

/-- Standard arithmetic formulas only. Numeral names realize every value
even if there are other, literally distinct, names for that same value. -/
theorem fixed_disquotation (ct : RawCT closed T) (c : ArithmeticClosing (V := V) closed) :
    ∀ {n} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (f : ℕ),
      (∀ i, v i < f) → ∀ e : NameEnv (V := V) closed,
      T (close (code p v f) e.1) ↔ V ⊧/(fun i => value (name e (v i : V)).1) p := by
  apply code_disquotation_of_surjective c.valuation (close_rawCS ct c)
  · intro e x a
    exact ⟨numeralName closed a, by dsimp only; rw [read_put]; exact numeral_value a⟩
  · intro e x y w h
    rw [keep_put e x y w h]

open TruthLib.EAPaperTransferFixedGraphs TruthLib.EASatisfactionTransfer
open TruthLib.EAPaperTransferSyntax

theorem fixedGraphs (ct : RawCT closed T) (c : ArithmeticClosing (V := V) closed)
    (targetClosed : Bool) :
    FixedGraphs paperSyntax (paperGraphs targetClosed) (read T)
      (fun e x => value (name (closed:=closed) e x).1) :=
  fixedGraphs_of_disquotation (read T) (fun e x => value (name (closed:=closed) e x).1)
    (fun p v f hf e => fixed_disquotation ct c p v f hf e) targetClosed

end TruthLib.EAPaperTruthDisquotation
