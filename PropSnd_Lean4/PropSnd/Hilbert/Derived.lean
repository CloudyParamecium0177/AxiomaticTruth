import PropSnd.Hilbert.Rules

/-!
# Round 3: derived rules of the fixed Hilbert calculus

The calculus is the round-2 calculus of `Hilbert/Calculus.lean` (Rosser's three
schemes, fifteen fixed tautology schemes, modus ponens); nothing is added to it.
Each rule below is a fixed derivation: a fixed number of scheme instances and modus
ponens steps, with its sentence letters instantiated by arbitrary (possibly
nonstandard) sentence codes. Internal proofs of nonstandard length are obtained by
iterating these rules along PA induction on arithmetic predicates.

* `kRule`: from `p`, infer `f → p`;
* `pair`: from `g → p` and `g → q`, infer `g → (p ∧ q)`;
* `cRule`: from `g → (q → r)` and `q`, infer `g → r`;
* `exportation`: from `(g ∧ c) → φ`, infer `g → (c → φ)`;
* `exFalso`: from `g → e`, infer `(g ∧ ¬e) → ψ` (uses Rosser's third scheme);
* `iffIntro`: from `(g ∧ c) → φ` and `(g ∧ φ) → c`, infer `g → (c ↔ φ)`.
-/

namespace PropSnd.Hilbert.Derived
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {Γ : V}

theorem sentImp' {p q : V} (sp : Sent p) (sq : Sent q) : Sent (imp p q) := sentImp _ _ sp sq
theorem sentIff' {p q : V} (sp : Sent p) (sq : Sent q) : Sent (iffCode p q) := sentIff _ _ sp sq

/-- Rosser's third scheme `(A → B) → (¬(B ∧ C) → ¬(C ∧ A))`. -/
theorem rosser3 (a b c : V) (sa : Sent a) (sb : Sent b) (sc : Sent c) :
    HPr Γ (imp (imp a b) (imp (Code.neg (Code.and b c)) (Code.neg (Code.and c a)))) :=
  HPr.scheme (s := Scheme.rosser₃) (by simp [Scheme.all, Scheme.base, Scheme.convenient])
    ![a, b, c, 0] (sent_params sa sb sc sent_zero)

/-- The scheme `A → (B → (A ∧ B))`. -/
theorem conjoinAx (p q : V) (sp : Sent p) (sq : Sent q) :
    HPr Γ (imp p (imp q (Code.and p q))) :=
  HPr.scheme (s := Scheme.conjoin) (by simp [Scheme.all, Scheme.base, Scheme.convenient])
    ![p, q, 0, 0] (sent_params sp sq sent_zero sent_zero)

/-- The scheme `(A → B) → ((B → C) → (A → C))`. -/
theorem transAx (p q r : V) (sp : Sent p) (sq : Sent q) (sr : Sent r) :
    HPr Γ (imp (imp p q) (imp (imp q r) (imp p r))) :=
  HPr.scheme (s := Scheme.trans) (by simp [Scheme.all, Scheme.base, Scheme.convenient])
    ![p, q, r, 0] (sent_params sp sq sr sent_zero)

/-- From `p`, infer `f → p`. -/
theorem kRule {p : V} (f : V) (h : HPr Γ p) (sp : Sent p) (sf : Sent f) : HPr Γ (imp f p) :=
  HRules.trans f (Code.and p f) p (HRules.attach p f h sp sf) (HRules.projLeft p f sp sf)
    sf (sentAnd _ _ sp sf) sp

/-- From `g → p` and `g → q`, infer `g → (p ∧ q)`. -/
theorem pair {g p q : V} (h1 : HPr Γ (imp g p)) (h2 : HPr Γ (imp g q))
    (sg : Sent g) (sp : Sent p) (sq : Sent q) : HPr Γ (imp g (Code.and p q)) := by
  have spq : Sent (Code.and p q) := sentAnd _ _ sp sq
  have sX : Sent (imp q (Code.and p q)) := sentImp' sq spq
  have sY : Sent (imp (Code.and p q) q) := sentImp' spq sq
  have s2 : HPr Γ (imp g (imp q (Code.and p q))) :=
    HRules.trans g p _ h1 (conjoinAx p q sp sq) sg sp sX
  have s4 : HPr Γ (imp (imp q (Code.and p q)) (iffCode (Code.and p q) q)) :=
    HRules.attach (imp (Code.and p q) q) (imp q (Code.and p q)) (HRules.projRight p q sp sq) sY sX
  have s5 : HPr Γ (imp g (iffCode (Code.and p q) q)) :=
    HRules.trans g _ _ s2 s4 sg sX (sentIff' spq sq)
  exact HRules.edgeBack g (Code.and p q) q h2 s5 sg spq sq

/-- From `g → (q → r)` and `q`, infer `g → r`. -/
theorem cRule {g q r : V} (h : HPr Γ (imp g (imp q r))) (hq : HPr Γ q)
    (sg : Sent g) (sq : Sent q) (sr : Sent r) : HPr Γ (imp g r) := by
  have gq : HPr Γ (imp g q) := kRule g hq sq sg
  have grq : HPr Γ (imp g (imp r q)) := kRule g (kRule r hq sq sr) (sentImp' sr sq) sg
  have giff : HPr Γ (imp g (iffCode q r)) := pair h grq sg (sentImp' sq sr) (sentImp' sr sq)
  exact HRules.edgeFwd g q r gq giff sg sq sr

/-- Exportation: from `(g ∧ c) → φ`, infer `g → (c → φ)`. -/
theorem exportation {g c φ : V} (h : HPr Γ (imp (Code.and g c) φ))
    (sg : Sent g) (sc : Sent c) (sφ : Sent φ) : HPr Γ (imp g (imp c φ)) := by
  have sgc : Sent (Code.and g c) := sentAnd _ _ sg sc
  have sK : Sent (Code.and c φ) := sentAnd _ _ sc sφ
  have h1 : HPr Γ (imp (Code.and g c) (Code.and c φ)) :=
    pair (HRules.projRight g c sg sc) h sgc sc sφ
  have h2 : HPr Γ (imp g (iffCode c (Code.and c φ))) :=
    HRules.finish g c _ h1 (HRules.projLeft c φ sc sφ) sg sc sK
  have h3 : HPr Γ (imp g (imp c (Code.and c φ))) :=
    HRules.trans g _ _ h2 (HRules.projLeft _ _ (sentImp' sc sK) (sentImp' sK sc))
      sg (sentIff' sc sK) (sentImp' sc sK)
  have h5 : HPr Γ (imp g (imp (imp (Code.and c φ) φ) (imp c φ))) :=
    HRules.trans g _ _ h3 (transAx c _ φ sc sK sφ) sg (sentImp' sc sK)
      (sentImp' (sentImp' sK sφ) (sentImp' sc sφ))
  exact cRule h5 (HRules.projRight c φ sc sφ) sg (sentImp' sK sφ) (sentImp' sc sφ)

/-- `¬(¬X ∧ X)`, from Rosser's third scheme and two identities. -/
theorem nonContradiction (x : V) (sx : Sent x) : HPr Γ (Code.neg (Code.and (Code.neg x) x)) :=
  HPr.mp (HPr.mp (rosser3 x x (Code.neg x) sx sx (sentNeg _ sx)) (HRules.identity x sx))
    (HRules.identity x sx)

/-- Ex falso under a guard: from `g → e`, infer `(g ∧ ¬e) → ψ`. -/
theorem exFalso {g e : V} (ψ : V) (h : HPr Γ (imp g e))
    (sg : Sent g) (se : Sent e) (sψ : Sent ψ) : HPr Γ (imp (Code.and g (Code.neg e)) ψ) := by
  have sX : Sent (Code.and g (Code.neg e)) := sentAnd _ _ sg (sentNeg _ se)
  have b : HPr Γ (imp (Code.neg ψ) (Code.neg (Code.and g (Code.neg e)))) :=
    kRule _ h (sentNeg _ sX) (sentNeg _ sψ)
  exact HPr.mp (HPr.mp (rosser3 (Code.neg ψ) (Code.neg (Code.and g (Code.neg e)))
    (Code.and g (Code.neg e)) (sentNeg _ sψ) (sentNeg _ sX) sX) b) (nonContradiction _ sX)

/-- From `(g ∧ c) → φ` and `(g ∧ φ) → c`, infer `g → (c ↔ φ)`. -/
theorem iffIntro {g c φ : V} (h1 : HPr Γ (imp (Code.and g c) φ)) (h2 : HPr Γ (imp (Code.and g φ) c))
    (sg : Sent g) (sc : Sent c) (sφ : Sent φ) : HPr Γ (imp g (iffCode c φ)) :=
  pair (exportation h1 sg sc sφ) (exportation h2 sg sφ sc) sg (sentImp' sc sφ) (sentImp' sφ sc)

end PropSnd.Hilbert.Derived
