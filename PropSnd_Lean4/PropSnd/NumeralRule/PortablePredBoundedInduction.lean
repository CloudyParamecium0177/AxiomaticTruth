import PropSnd.NumeralRule.PortableBoundedInitialMap

namespace ATPortableBounded

/-- Exactly the old bounded raw-induction constructors, with successor written
as addition of one. The predicate is arbitrary, not a satisfaction oracle. -/
inductive PredFormula : Nat → Type
  | eq (a b : Term n) : PredFormula n
  | less (a b : Term n) : PredFormula n
  | pred (t : Term n) : PredFormula n
  | neg (a : PredFormula n) : PredFormula n
  | conj (a b : PredFormula n) : PredFormula n
  | exLt (t : Term n) (a : PredFormula (n+1)) : PredFormula n

def PredFormula.holds {M : Type} [OfNat M 0] [OfNat M 1] [Add M] [Mul M] [LT M]
    (T : M → Prop) : PredFormula n → (Fin n → M) → Prop
  | .eq a b, e => a.val e = b.val e
  | .less a b, e => a.val e < b.val e
  | .pred t, e => T (t.val e)
  | .neg a, e => ¬a.holds T e
  | .conj a b, e => a.holds T e ∧ b.holds T e
  | .exLt t a, e => ∃ x < t.val e, a.holds T (Fin.cases x e)

variable {A B : Type}
    [OfNat A 0] [OfNat A 1] [Add A] [Mul A] [LT A]
    [OfNat B 0] [OfNat B 1] [Add B] [Mul B] [LT B]

theorem InitialArithmeticMap.compose_push (f : InitialArithmeticMap A B) (x : A)
    (a : Fin n → A) :
    f.app ∘ Fin.cases x a = Fin.cases (f.app x) (f.app ∘ a) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem InitialArithmeticMap.preserves_pred (f : InitialArithmeticMap A B)
    (T : B → Prop) (p : PredFormula n) (e : Fin n → A) :
    p.holds T (f.app ∘ e) ↔ p.holds (T ∘ f.app) e := by
  induction p with
  | eq t u => simp only [PredFormula.holds, ← f.map_term, f.injective.eq_iff]
  | less t u => simp only [PredFormula.holds, ← f.map_term, f.lt_iff]
  | pred t => simp only [PredFormula.holds, ← f.map_term, Function.comp_apply]
  | neg p ih => exact not_congr (ih e)
  | conj p q hp hq => exact and_congr (hp e) (hq e)
  | exLt t p ih =>
    simp only [PredFormula.holds, ← f.map_term]
    constructor
    · rintro ⟨y,hy,hp⟩
      obtain ⟨x,rfl⟩ := f.initial hy
      rw [← f.compose_push] at hp
      exact ⟨x,(f.lt_iff _ _).mp hy,(ih _).mp hp⟩
    · rintro ⟨x,hx,hp⟩
      refine ⟨f.app x,(f.lt_iff _ _).mpr hx,?_⟩
      rw [← f.compose_push]
      exact (ih _).mpr hp

def PredBoundedInduction {M : Type} [OfNat M 0] [OfNat M 1] [Add M] [Mul M] [LT M]
    (T : M → Prop) : Prop :=
  ∀ (k : Nat) (q : PredFormula (k+1)) (e : Fin k → M),
    q.holds T (Fin.cases 0 e) →
    (∀ x, q.holds T (Fin.cases x e) → q.holds T (Fin.cases (x+1) e)) →
    ∀ x, q.holds T (Fin.cases x e)

/-- Introduce a new parameter immediately after the induction variable.
This shifts all higher variables and leaves depth zero fixed. -/
def Term.rename (r : Fin n → Fin m) : Term n → Term m
  | .var i => .var (r i)
  | .zero => .zero
  | .one => .one
  | .add x y => .add (x.rename r) (y.rename r)
  | .mul x y => .mul (x.rename r) (y.rename r)

omit [LT A] in
theorem Term.val_rename (r : Fin n → Fin m) (t : Term n) (e : Fin m → A) :
    (t.rename r).val e = t.val (e ∘ r) := by
  induction t <;> simp [Term.rename, Term.val, *]

def liftRen (r : Fin n → Fin m) : Fin (n+1) → Fin (m+1) :=
  Fin.cases 0 (fun i => (r i).succ)

def PredFormula.rename (r : Fin n → Fin m) : PredFormula n → PredFormula m
  | .eq x y => .eq (x.rename r) (y.rename r)
  | .less x y => .less (x.rename r) (y.rename r)
  | .pred x => .pred (x.rename r)
  | .neg p => .neg (p.rename r)
  | .conj p q => .conj (p.rename r) (q.rename r)
  | .exLt t p => .exLt (t.rename r) (p.rename (liftRen r))

theorem PredFormula.holds_rename (T : A → Prop) (p : PredFormula n) :
    ∀ {m} (r : Fin n → Fin m) (e : Fin m → A),
    (p.rename r).holds T e ↔ p.holds T (e ∘ r) := by
  induction p with
  | eq t u => intro m r e; simp [PredFormula.rename,PredFormula.holds,Term.val_rename]
  | less t u => intro m r e; simp [PredFormula.rename,PredFormula.holds,Term.val_rename]
  | pred t => intro m r e; simp [PredFormula.rename,PredFormula.holds,Term.val_rename]
  | neg p ih => intro m r e; exact not_congr (ih r e)
  | conj p q hp hq => intro m r e; exact and_congr (hp r e) (hq r e)
  | exLt t p ih =>
    intro m r e
    have hh (x : A) : (Fin.cases x e ∘ liftRen r) = Fin.cases x (e ∘ r) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp [PredFormula.rename,PredFormula.holds,Term.val_rename,ih,hh]

private def guard (q : PredFormula (k+1)) : PredFormula (k+2) :=
  let less : PredFormula (k+2) := .less (.var 0) (.var 1)
  .neg (.conj less (.neg (q.rename (liftRen Fin.succ))))

private theorem guard_eval (T : B → Prop) (q : PredFormula (k+1)) (x b : B) (e : Fin k → B) :
    (guard q).holds T (Fin.cases x (Fin.cases b e)) ↔
      (x < b → q.holds T (Fin.cases x e)) := by
  classical
  have hh : (Fin.cases x (Fin.cases b e) ∘ liftRen Fin.succ) = Fin.cases x e := by
    funext i
    cases i using Fin.cases <;> rfl
  have he : (Fin.cases x (Fin.cases b e) : Fin (k+2) → B) 1 = b := rfl
  simp [guard,PredFormula.holds,Term.val,PredFormula.holds_rename,hh,he]

/-- Bounded induction pulls back to the initial domain for its literal
restricted predicate. No expanded-model elementarity and no assertion
that unbounded compositional quantifier axioms pull back. -/
theorem InitialArithmeticMap.predInduction_pullback (f : InitialArithmeticMap A B)
    (T : B → Prop) (hI : PredBoundedInduction T)
    (lt_succ_self : ∀ x : B, x < x+1)
    (lt_of_succ_lt : ∀ {x b : B}, x+1 < b → x < b) :
    PredBoundedInduction (T ∘ f.app) := by
  intro k q a h0 hs x
  let b := f.app x + 1
  let v := f.app ∘ a
  have g0 : (guard q).holds T (Fin.cases 0 (Fin.cases b v)) := by
    apply (guard_eval T q _ _ _).mpr
    intro _
    have hh := (f.preserves_pred T q (Fin.cases 0 a)).mpr h0
    rwa [f.compose_push,f.map_zero] at hh
  have gs (y : B) : (guard q).holds T (Fin.cases y (Fin.cases b v)) →
      (guard q).holds T (Fin.cases (y+1) (Fin.cases b v)) := by
    intro hy
    apply (guard_eval T q _ _ _).mpr
    intro hb
    have hyb := lt_of_succ_lt hb
    have eq : y+1 < f.app (x+1) := by
      simpa only [f.map_add,f.map_one] using hb
    obtain ⟨u,rfl⟩ := f.initial (lt_of_succ_lt eq)
    have hu := (guard_eval T q _ _ _).mp hy hyb
    have hi := (f.preserves_pred T q (Fin.cases u a)).mp (by rwa [f.compose_push])
    have hn := (f.preserves_pred T q (Fin.cases (u+1) a)).mpr (hs u hi)
    rwa [f.compose_push,f.map_add,f.map_one] at hn
  have hx := (guard_eval T q _ _ _).mp (hI _ _ _ g0 gs (f.app x)) (lt_succ_self _)
  apply (f.preserves_pred T q (Fin.cases x a)).mp
  rwa [f.compose_push]

#print axioms InitialArithmeticMap.preserves_pred
#print axioms InitialArithmeticMap.predInduction_pullback
end ATPortableBounded
