import TruthLib.EAFixedGraphWords
import TruthLib.EASyntax.Words

namespace TruthLib.EAFixedGraphDisquotation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFixedGraphWords TruthLib.EAWordConstructors TruthLib.EAStrings
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix


variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem legal_termCode {n} (p : ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) :
    TermWord (termCode p v : V) := by
  induction p with
  | bvar i => exact legal_var _
  | fvar x => exact x.elim
  | func f ts ih =>
    cases f with
    | zero => exact legal_zero
    | one => exact legal_next legal_zero
    | add => exact legal_sum (ih 0) (ih 1)
    | mul => exact legal_prod (ih 0) (ih 1)

private theorem legal_relationCode {n m : ℕ} (r : (ℒₒᵣ).Rel m)
    (ts : Fin m → ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) (fresh : ℕ) :
    FormulaWord (relationCode r ts v fresh : V) := by
  cases r with
  | eq => exact legal_eql (legal_termCode _ _) (legal_termCode _ _)
  | lt => exact legal_ex _ (legal_eql (legal_next (legal_sum (legal_termCode _ _) (legal_var _)))
      (legal_termCode _ _))

theorem legal_code {n} (p : ArithmeticSemisentence n) :
    ∀ (v : Fin n → ℕ) (fresh : ℕ), FormulaWord (code p v fresh : V) := by
  induction p using Semiformula.rec' with
  | hverum => intro v fresh; exact legal_eql legal_zero legal_zero
  | hfalsum => intro v fresh; exact legal_neg (legal_eql legal_zero legal_zero)
  | hrel r ts => intro v f; exact legal_relationCode r ts v f
  | hnrel r ts => intro v f; exact legal_neg (legal_relationCode r ts v f)
  | hand l r ihl ihr => intro v f; exact legal_meet (ihl _ _) (ihr _ _)
  | hor l r ihl ihr => intro v f; exact legal_join (ihl _ _) (ihr _ _)
  | hall p ih => intro v f; exact legal_all _ (ih _ _)
  | hexs p ih => intro v f; exact legal_ex _ (ih _ _)

/-- One-node satisfaction clauses on actual words, only on well-formed
inputs; unlike assumptions on all raw codes, these can be realized for
a typed satisfaction predicate which rejects malformed strings.
The type W is inferred from the update: a value for dense environments,
a literal name for term environments. No extensionality is required. -/
structure RawCS {Env W : Type} (R : V → Env → Prop) (eval : V → Env → V)
    (put : Env → V → W → Env) : Prop where
  eql : ∀ s t e, TermWord s → TermWord t → (R (eql s t) e ↔ eval s e = eval t e)
  neg : ∀ p e, FormulaWord p → (R (neg p) e ↔ ¬R p e)
  meet : ∀ p q e, FormulaWord p → FormulaWord q → (R (meet p q) e ↔ R p e ∧ R q e)
  join : ∀ p q e, FormulaWord p → FormulaWord q → (R (join p q) e ↔ R p e ∨ R q e)
  ex : ∀ x p e, FormulaWord p → (R (ex x p) e ↔ ∃ a, R p (put e x a))
  all : ∀ x p e, FormulaWord p → (R (all x p) e ↔ ∀ a, R p (put e x a))

private theorem term_disquote {Env : Type} {eval : V → Env → V} {read : Env → V → V}
    (ar : RawTerms eval read) {n} (p : ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) (e : Env) :
    eval (termCode p v) e = p.valb (fun i => read e (v i : V)) := by
  induction p with
  | bvar i => exact ar.var _ _
  | fvar x => exact x.elim
  | func f ts ih =>
    cases f with
    | zero => exact ar.zero _
    | one =>
      change eval (next zero) e = 1
      rw [ar.next _ _ legal_zero, ar.zero, zero_add]
    | add =>
      change eval (sum (termCode (ts 0) v) (termCode (ts 1) v)) e = _
      rw [ar.sum _ _ _ (legal_termCode _ _) (legal_termCode _ _), ih 0, ih 1]
      rfl
    | mul =>
      change eval (prod (termCode (ts 0) v) (termCode (ts 1) v)) e = _
      rw [ar.prod _ _ _ (legal_termCode _ _) (legal_termCode _ _), ih 0, ih 1]
      rfl

private theorem strict_order_as_difference (a b : V) :
    (∃ d, a+d+1 = b) ↔ a < b := by
  constructor
  · rintro ⟨d,rfl⟩
    exact le_self_add.trans_lt (lt_add_one _)
  · intro h
    obtain ⟨z,hz,he⟩ := lt_iff_exists_add.mp h
    obtain ⟨d, rfl⟩ := eq_succ_of_pos hz
    exact ⟨d,by simpa [add_assoc] using he.symm⟩

private theorem relation_disquote {Env W : Type} {eval : V → Env → V} {R : V → Env → Prop}
    {read : Env → V → V} {put : Env → V → W → Env} (ar : RawTerms eval read) (cs : RawCS R eval put)
    (onto : ∀ e x, Function.Surjective (fun w => read (put e x w) x))
    (keep : ∀ e x y a, x ≠ y → read (put e x a) y = read e y)
    {n m} (r : (ℒₒᵣ).Rel m) (ts : Fin m → ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) (f : ℕ)
    (hf : ∀ i, v i < f) (e : Env) :
    R (relationCode r ts v f) e ↔
      V ⊧/(fun i => read e (v i : V)) (Semiformula.rel r ts) := by
  cases r with
  | eq =>
    change R (eql (termCode (ts 0) v) (termCode (ts 1) v)) e ↔ _
    rw [cs.eql _ _ _ (legal_termCode _ _) (legal_termCode _ _), term_disquote ar,term_disquote ar]
    rfl
  | lt =>
    change R (ex (f:V) (eql (next (sum (termCode (ts 0) v) (var (f:V)))) (termCode (ts 1) v))) e ↔ _
    rw [cs.ex _ _ _ (legal_eql (legal_next (legal_sum (legal_termCode _ _) (legal_var _))) (legal_termCode _ _))]
    have eqa (i : Fin n) (a : W) : read (put e (f:V) a) (v i : V) = read e (v i : V) :=
      keep _ _ _ _ (ne_of_gt (Nat.cast_lt.mpr (hf i)))
    simp only [cs.eql _ _ _ (legal_next (legal_sum (legal_termCode _ _) (legal_var _))) (legal_termCode _ _),
      ar.next _ _ (legal_sum (legal_termCode _ _) (legal_var _)),
      ar.sum _ _ _ (legal_termCode _ _) (legal_var _), ar.var,term_disquote ar,eqa]
    change (∃ w : W, _ = _) ↔ _ < _
    rw [← strict_order_as_difference, (onto e (f : V)).exists]

/-- For standard arithmetic templates, the updated variable only needs to
range over the whole model at each environment and index. Names need not
be unique; the map to values can even depend on the old environment.
No induction is taken over nonstandard formula codes or truth. -/
theorem code_disquotation_of_surjective {Env W : Type} {eval : V → Env → V} {R : V → Env → Prop}
    {read : Env → V → V} {put : Env → V → W → Env} (ar : RawTerms eval read) (cs : RawCS R eval put)
    (onto : ∀ e x, Function.Surjective (fun w => read (put e x w) x))
    (keep : ∀ e x y a, x ≠ y → read (put e x a) y = read e y) :
    ∀ {n} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (f : ℕ),
      (∀ i, v i < f) → ∀ e,
      (R (code p v f) e ↔ V ⊧/(fun i => read e (v i : V)) p) := by
  intro n p
  induction p using Semiformula.rec' with
  | hverum =>
    intro v f hf e
    change R (eql zero zero) e ↔ True
    simp [cs.eql _ _ _ legal_zero legal_zero]
  | hfalsum =>
    intro v f hf e
    change R (neg (eql zero zero)) e ↔ False
    simp [cs.neg _ _ (legal_eql legal_zero legal_zero), cs.eql _ _ _ legal_zero legal_zero]
  | hrel r ts =>
    intro v f hf e
    exact relation_disquote ar cs onto keep r ts v f hf e
  | hnrel r ts =>
    intro v f hf e
    change R (neg (relationCode r ts v f)) e ↔ ¬ (V ⊧/(fun i => read e (v i : V)) (Semiformula.rel r ts))
    rw [cs.neg _ _ (legal_relationCode _ _ _ _),relation_disquote ar cs onto keep r ts v f hf e]
  | hand p q ihp ihq =>
    intro v f hf e
    change R (meet (code p v f) (code q v f)) e ↔
      (V ⊧/(fun i => read e (v i : V)) p) ∧ (V ⊧/(fun i => read e (v i : V)) q)
    rw [cs.meet _ _ _ (legal_code _ _ _) (legal_code _ _ _),ihp _ _ hf,ihq _ _ hf]
  | hor p q ihp ihq =>
    intro v f hf e
    change R (join (code p v f) (code q v f)) e ↔
      (V ⊧/(fun i => read e (v i : V)) p) ∨ (V ⊧/(fun i => read e (v i : V)) q)
    rw [cs.join _ _ _ (legal_code _ _ _) (legal_code _ _ _),ihp _ _ hf,ihq _ _ hf]
  | hall p ih | hexs p ih =>
    intro v f hf e
    have hf' : ∀ i, (f :> v) i < f+1 := by
      intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => exact (hf i).trans (by simp)
    have sub (w : W) :
        R (code p (f :> v) (f+1)) (put e (f:V) w) ↔
          V ⊧/(read (put e (f:V) w) (f:V) :> (fun i => read e (v i : V))) p := by
      have henv : (fun i => read (put e (f:V) w) (((f :> v) i) : V)) =
          (read (put e (f:V) w) (f:V) :> (fun i => read e (v i : V))) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact keep _ _ _ _ (ne_of_gt (Nat.cast_lt.mpr (hf i)))
      rw [ih _ _ hf', henv]
    first
    | change R (all (f:V) (code p (f :> v) (f+1))) e ↔
        ∀ a : V, V ⊧/(a :> (fun i => read e (v i : V))) p
      rw [cs.all _ _ _ (legal_code _ _ _), (onto e (f : V)).forall]
      exact forall_congr' sub
    | change R (ex (f:V) (code p (f :> v) (f+1))) e ↔
        ∃ a : V, V ⊧/(a :> (fun i => read e (v i : V))) p
      rw [cs.ex _ _ _ (legal_code _ _ _), (onto e (f : V)).exists]
      exact exists_congr sub

/-- The original value-update theorem is the special case where a value
is its own witness; the complete formula induction is shared. -/
theorem code_disquotation {Env : Type} {eval : V → Env → V} {R : V → Env → Prop}
    {read : Env → V → V} {put : Env → V → V → Env} (ar : RawTerms eval read) (cs : RawCS R eval put)
    (rd : ∀ e x a, read (put e x a) x = a)
    (keep : ∀ e x y a, x ≠ y → read (put e x a) y = read e y) :
    ∀ {n} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (f : ℕ),
      (∀ i, v i < f) → ∀ e,
      (R (code p v f) e ↔ V ⊧/(fun i => read e (v i : V)) p) :=
  code_disquotation_of_surjective ar cs (fun e x a => ⟨a, rd e x a⟩) keep

/-- Fixed graph disquotation now uses the actual serializer, lexical value
scan and dense internal environment update; only the six CS clauses on
legal words remain as semantic input. -/
theorem actual_code_disquotation {R : V → V → Prop}
    (cs : RawCS R wordValue densePut) {n} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (f : ℕ)
    (hf : ∀ i, v i < f) (e : V) :
    R (code p v f) e ↔ V ⊧/(fun i => znth e (v i : V)) p :=
  code_disquotation actualRawTerms cs
    (fun e x a => by rw [densePut_read,ite_eq_left rfl])
    (fun e x y a h => by rw [densePut_read,ite_eq_right h.symm]) p v f hf e

end TruthLib.EAFixedGraphDisquotation
