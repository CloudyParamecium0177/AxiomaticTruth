import PropSnd.Arithmetic.Calculus
import PropSnd.Arithmetic.Closed

namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem sentIff (p q : V) (hp : Sent p) (hq : Sent q) : Sent (iffCode p q) := by
  intro x r; simp [hp x r,hq x r]
theorem sentImp (p q : V) (hp : Sent p) (hq : Sent q) : Sent (imp p q) := by
  intro x r; simp [hp x r,hq x r]
theorem sentOr (p q : V) (hp : Sent p) (hq : Sent q) : Sent (Code.or p q) := by
  intro x r; simp [hp x r,hq x r]
theorem sentEdge (b a i j : V) : Sent (Edge b (num a) i j) := by
  rw [edge_num]; apply sentIff <;> apply sentZ
theorem sentTop : Sent (Code.top : V) := sentImp _ _ sentZeroEq sentZeroEq

macro "sentence_code" : tactic =>
  `(tactic| solve_by_elim (config := {maxDepth := 8, transparency := .reducible}) only
    [sentZ, sentE, sentG, sentMx, sentRow, sentEntry, sentIff, sentImp, sentOr, sentEdge,
     sentZeroEq, sentTop, sentAnd, sentNeg, *])

namespace Rules
theorem identity (p : V)
    (sp : Sent p := by sentence_code)
    : Pr (Code.imp p p) :=
  Sequent.Rules.identity (calculus Sent sentNeg sentAnd) ⟨p,sp⟩ 

theorem reflexive (p : V)
    (sp : Sent p := by sentence_code)
    : Pr (Code.iffCode p p) :=
  Sequent.Rules.reflexive (calculus Sent sentNeg sentAnd) ⟨p,sp⟩ 

theorem conjoin (p q : V)
    (h0 : Pr p)
    (h1 : Pr q)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : Pr (Code.and p q) :=
  Sequent.Rules.conjoin (calculus Sent sentNeg sentAnd) ⟨p,sp⟩ ⟨q,sq⟩ h0 h1

theorem projLeft (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : Pr (Code.imp (Code.and p q) p) :=
  Sequent.Rules.projLeft (calculus Sent sentNeg sentAnd) ⟨p,sp⟩ ⟨q,sq⟩ 

theorem projRight (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : Pr (Code.imp (Code.and p q) q) :=
  Sequent.Rules.projRight (calculus Sent sentNeg sentAnd) ⟨p,sp⟩ ⟨q,sq⟩ 

theorem injLeft (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : Pr (Code.imp p (Code.or p q)) :=
  Sequent.Rules.injLeft (calculus Sent sentNeg sentAnd) ⟨p,sp⟩ ⟨q,sq⟩ 

theorem injRight (p q : V)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : Pr (Code.imp q (Code.or p q)) :=
  Sequent.Rules.injRight (calculus Sent sentNeg sentAnd) ⟨p,sp⟩ ⟨q,sq⟩ 

theorem trans (p q r : V)
    (h0 : Pr (Code.imp p q))
    (h1 : Pr (Code.imp q r))
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    (sr : Sent r := by sentence_code)
    : Pr (Code.imp p r) :=
  Sequent.Rules.trans (calculus Sent sentNeg sentAnd) ⟨p,sp⟩ ⟨q,sq⟩ ⟨r,sr⟩ h0 h1

theorem start (e g p : V)
    (h0 : Pr (Code.imp e p))
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    : Pr (Code.imp (Code.and e g) p) :=
  Sequent.Rules.start (calculus Sent sentNeg sentAnd) ⟨e,se⟩ ⟨g,sg⟩ ⟨p,sp⟩ h0

theorem edgeFwd (g p r : V)
    (h0 : Pr (Code.imp g p))
    (h1 : Pr (Code.imp g (Code.iffCode p r)))
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sr : Sent r := by sentence_code)
    : Pr (Code.imp g r) :=
  Sequent.Rules.edgeFwd (calculus Sent sentNeg sentAnd) ⟨g,sg⟩ ⟨p,sp⟩ ⟨r,sr⟩ h0 h1

theorem edgeBack (g p r : V)
    (h0 : Pr (Code.imp g r))
    (h1 : Pr (Code.imp g (Code.iffCode p r)))
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sr : Sent r := by sentence_code)
    : Pr (Code.imp g p) :=
  Sequent.Rules.edgeBack (calculus Sent sentNeg sentAnd) ⟨g,sg⟩ ⟨p,sp⟩ ⟨r,sr⟩ h0 h1

theorem impossible (e g z v : V)
    (h0 : Pr (Code.imp (Code.and e g) z))
    (h1 : Pr (Code.imp e (Code.neg z)))
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sz : Sent z := by sentence_code)
    (sv : Sent v := by sentence_code)
    : Pr (Code.imp (Code.and e g) v) :=
  Sequent.Rules.impossible (calculus Sent sentNeg sentAnd) ⟨e,se⟩ ⟨g,sg⟩ ⟨z,sz⟩ ⟨v,sv⟩ h0 h1

theorem rowGood (e g p : V)
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    : Pr (Code.imp (Code.and e (Code.and g p)) p) :=
  Sequent.Rules.rowGood (calculus Sent sentNeg sentAnd) ⟨e,se⟩ ⟨g,sg⟩ ⟨p,sp⟩ 

theorem rowBad (e g p v : V)
    (h0 : Pr (Code.imp (Code.and e g) v))
    (se : Sent e := by sentence_code)
    (sg : Sent g := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sv : Sent v := by sentence_code)
    : Pr (Code.imp (Code.and e (Code.and g p)) v) :=
  Sequent.Rules.rowBad (calculus Sent sentNeg sentAnd) ⟨e,se⟩ ⟨g,sg⟩ ⟨p,sp⟩ ⟨v,sv⟩ h0

theorem orCases (g e p q : V)
    (h0 : Pr (Code.imp (Code.and g p) e))
    (h1 : Pr (Code.imp (Code.and g q) e))
    (sg : Sent g := by sentence_code)
    (se : Sent e := by sentence_code)
    (sp : Sent p := by sentence_code)
    (sq : Sent q := by sentence_code)
    : Pr (Code.imp (Code.and g (Code.or p q)) e) :=
  Sequent.Rules.orCases (calculus Sent sentNeg sentAnd) ⟨g,sg⟩ ⟨e,se⟩ ⟨p,sp⟩ ⟨q,sq⟩ h0 h1

theorem attach (p f : V)
    (h0 : Pr p)
    (sp : Sent p := by sentence_code)
    (sf : Sent f := by sentence_code)
    : Pr (Code.imp f (Code.and p f)) :=
  Sequent.Rules.attach (calculus Sent sentNeg sentAnd) ⟨p,sp⟩ ⟨f,sf⟩ h0

theorem finish (g c p : V)
    (h0 : Pr (Code.imp (Code.and g c) p))
    (h1 : Pr (Code.imp p c))
    (sg : Sent g := by sentence_code)
    (sc : Sent c := by sentence_code)
    (sp : Sent p := by sentence_code)
    : Pr (Code.imp g (Code.iffCode c p)) :=
  Sequent.Rules.finish (calculus Sent sentNeg sentAnd) ⟨g,sg⟩ ⟨c,sc⟩ ⟨p,sp⟩ h0 h1

end Rules
end PropSnd.Arithmetic
