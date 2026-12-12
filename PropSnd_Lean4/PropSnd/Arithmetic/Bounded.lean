import PropSnd.Arithmetic.Checks
import PropSnd.Arithmetic.Sequential

/-! Bounded induction for the sentence-restricted predicate. For each fixed
bounded formula of arithmetic with truth, compile an arithmetic *sentence*
whose truth has the same value. Bounded existential quantification is an
application of D to a coded vector. Induction on the standard syntax of the
schema is external; induction on nonstandard indices uses sequentialInduction. -/
namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Code

inductive BTerm (k : Nat) where
  | var (i : Fin k)
  | zero
  | succ (t : BTerm k)
  | add (t u : BTerm k)
  | mul (t u : BTerm k)

/-- De Bruijn variables. The bound is outside the scope of the new variable.
Negation and conjunction form a complete Boolean basis. -/
inductive BFormula : Nat → Type where
  | eqt (t u : BTerm k) : BFormula k
  | less (t u : BTerm k) : BFormula k
  | truth (t : BTerm k) : BFormula k
  | neg (p : BFormula k) : BFormula k
  | conj (p q : BFormula k) : BFormula k
  | exLt (t : BTerm k) (p : BFormula (k+1)) : BFormula k

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def BTerm.compile : BTerm k → Program
  | .var i => .entry .arg (.constant i.val)
  | .zero => .zero
  | .succ t => .plus t.compile .one
  | .add t u => .plus t.compile u.compile
  | .mul t u => .times t.compile u.compile

noncomputable def BTerm.val (t : BTerm k) (e : V) := t.compile.eval e

def Ts (T : V → Prop) (f : V) := Sent f ∧ T f

def BFormula.holds (T : V → Prop) : BFormula k → V → Prop
  | .eqt t u, e => t.val e = u.val e
  | .less t u, e => t.val e < u.val e
  | .truth t, e => Ts T (t.val e)
  | .neg p, e => ¬p.holds T e
  | .conj p q, e => p.holds T e ∧ q.holds T e
  | .exLt t p, e => ∃ i < t.val e, p.holds T (adjoin i e)

private def truthBit (test : Program) := Program.condEq test .one (.eqn .zero .zero) (.neg (.eqn .zero .zero))

/-- Evaluate the inner program on a valuation extended by its new variable. -/
private def atIndex (p : Program) := Program.call p (.plus (.pair Program.k Program.par) .one)

def BFormula.compile : BFormula k → Program
  | .eqt t u => truthBit (.testEq t.compile u.compile)
  | .less t u => truthBit (.testLt t.compile u.compile)
  | .truth t => .condEq (.call .sentenceTest t.compile) .one t.compile (.neg (.eqn .zero .zero))
  | .neg p => .neg p.compile
  | .conj p q => .conj p.compile q.compile
  | .exLt t p => .call (.selector .arg) (.table (atIndex p.compile) t.compile .arg)

private theorem atomTrue {T : V → Prop} (ct : TruthLaws T) : T (zeroEq : V) :=
  (ct.atom _ _ (by intro x r; simp) (by intro x r; simp)).mpr rfl

private theorem bitSpec {T : V → Prop} (ct : TruthLaws T) (p : Program) (e : V) :
    Sent ((truthBit p).eval e) ∧ (T ((truthBit p).eval e) ↔ p.eval e=1) := by
  by_cases h : p.eval e=1
  · simpa [truthBit,h,zeroEq] using And.intro (sentZeroEq (V := V)) (atomTrue ct)
  · have bad := (ct.neg _ sentZeroEq).not.mpr (Classical.not_not.mpr (atomTrue ct))
    simpa [truthBit,h,zeroEq] using And.intro (sentNeg _ (sentZeroEq (V := V))) bad

private theorem atIndex_nth (p : Program) (n e i : V) (hi : i<n) :
    nth (Program.tab (atIndex p) n e) i = p.eval (adjoin i e) := by
  rw [Program.tab_entry _ _ _ _ hi]
  simp [atIndex,Program.k,Program.par,adjoin_def]

/-- The compiled program contains no truth predicate; correctness uses
exactDisjunction precisely at bounded existential quantifiers. -/
theorem BFormula.compile_spec {T : V → Prop} (ct : TruthLaws T) (φ : BFormula k) (e : V) :
    Sent (φ.compile.eval e) ∧ (T (φ.compile.eval e) ↔ φ.holds T e) := by
  induction φ generalizing e with
  | eqt t u => simpa [compile,holds,BTerm.val] using bitSpec ct (.testEq t.compile u.compile) e
  | less t u => simpa [compile,holds,BTerm.val] using bitSpec ct (.testLt t.compile u.compile) e
  | truth t =>
    by_cases h : Sent (t.val e)
    · simp [compile,holds,Ts,BTerm.val,show Sent (t.compile.eval e) from h]
    · have bad := (ct.neg _ sentZeroEq).not.mpr (Classical.not_not.mpr (atomTrue ct))
      simpa [compile,holds,Ts,BTerm.val,show ¬Sent (t.compile.eval e) from h,zeroEq] using
        And.intro (sentNeg _ (sentZeroEq (V := V))) bad
  | neg p ih =>
    obtain ⟨hp,h⟩ := ih e
    simp only [compile,interp_neg,holds]
    exact ⟨sentNeg _ hp,(ct.neg _ hp).trans h.not⟩
  | conj p q ip iq =>
    obtain ⟨hp,h⟩ := ip e
    obtain ⟨hq,g⟩ := iq e
    simp only [compile,interp_conj,holds]
    exact ⟨sentAnd _ _ hp hq,(ct.and _ _ hp hq).trans (and_congr h g)⟩
  | exLt t p ih =>
    let s := Program.tab (atIndex p.compile) (t.val e) e
    have lenS : len s=t.val e := Program.len_tab .. 
    have entry (i : V) (hi : i<t.val e) : nth s i=p.compile.eval (adjoin i e) := atIndex_nth _ _ _ _ hi
    have legal : SentSeq s := by
      intro i hi; rw [lenS] at hi; rw [entry _ hi]; exact (ih _).1
    simp only [compile,Program.eval_call,holds]
    change Sent (D s) ∧ (T (D s) ↔ ∃ i < t.val e, p.holds T (adjoin i e))
    refine ⟨sentD s legal,(exactDisjunction ct s legal).trans ?_⟩
    rw [lenS]
    exact exists_congr (fun i => and_congr_right (fun hi => by rw [entry _ hi]; exact (ih (adjoin i e)).2))

/-- Full bounded induction schema for Tₛ. Parameter valuations may contain
arbitrary elements of the PA model. -/
theorem boundedInduction {T : V → Prop} (ct : TruthLaws T) (φ : BFormula (k+1)) (params : V)
    (initial : φ.holds T (adjoin 0 params))
    (step : ∀ i : V, φ.holds T (adjoin i params) → φ.holds T (adjoin (i+1) params)) :
    ∀ i : V, φ.holds T (adjoin i params) := by
  intro b
  let s := Program.tab (atIndex φ.compile) (b+1) params
  have lenS : len s=b+1 := Program.len_tab ..
  have row (i : V) (hi : i<len s) : Sent (nth s i) ∧ (T (nth s i) ↔ φ.holds T (adjoin i params)) := by
    rw [show nth s i = _ from atIndex_nth φ.compile _ params i (lenS ▸ hi)]
    exact φ.compile_spec ct _
  have pos : (0:V)<len s := by simp [lenS]
  have last : b<len s := by simp [lenS]
  apply (row b last).2.mp
  apply sequentialInduction ct s (fun i hi => (row i hi).1) ((row 0 pos).2.mpr initial) _ b last
  intro i hi good
  exact (row _ hi).2.mpr (step i ((row i (lt_trans (by simp) hi)).2.mp good))

end PropSnd.Arithmetic
