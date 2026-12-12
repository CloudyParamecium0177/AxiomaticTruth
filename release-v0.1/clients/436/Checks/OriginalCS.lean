import TruthLib.EAFixedGraphDisquotation
/- Copy the exact six fields of the third-round value restriction,
with only the structure name and surrounding namespace changed. -/
namespace IndependentR4.OriginalCS
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFixedGraphWords TruthLib.EAWordConstructors TruthLib.EAStrings
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix TruthLib.EAFixedGraphDisquotation
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

structure ValueCS {Env : Type} (R : V → Env → Prop) (eval : V → Env → V)
    (put : Env → V → V → Env) : Prop where
  eql : ∀ s t e, TermWord s → TermWord t → (R (eql s t) e ↔ eval s e = eval t e)
  neg : ∀ p e, FormulaWord p → (R (neg p) e ↔ ¬R p e)
  meet : ∀ p q e, FormulaWord p → FormulaWord q → (R (meet p q) e ↔ R p e ∧ R q e)
  join : ∀ p q e, FormulaWord p → FormulaWord q → (R (join p q) e ↔ R p e ∨ R q e)
  ex : ∀ x p e, FormulaWord p → (R (ex x p) e ↔ ∃ a, R p (put e x a))
  all : ∀ x p e, FormulaWord p → (R (all x p) e ↔ ∀ a, R p (put e x a))


theorem exact_value {E : Type} (R : V → E → Prop) (eval : V → E → V)
    (put : E → V → V → E) :
    ValueCS R eval put ↔ RawCS (W := V) R eval put :=
  ⟨fun h => ⟨h.eql,h.neg,h.meet,h.join,h.ex,h.all⟩,
   fun h => ⟨h.eql,h.neg,h.meet,h.join,h.ex,h.all⟩⟩

theorem recover_disquotation {Env : Type} {eval : V → Env → V} {R : V → Env → Prop}
    {read : Env → V → V} {put : Env → V → V → Env} (ar : RawTerms eval read) (cs : ValueCS R eval put)
    (rd : ∀ e x a, read (put e x a) x = a)
    (keep : ∀ e x y a, x ≠ y → read (put e x a) y = read e y) :
    ∀ {n} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (f : ℕ),
      (∀ i, v i < f) → ∀ e,
      (R (code p v f) e ↔ V ⊧/(fun i => read e (v i : V)) p) := by
  exact code_disquotation ar ((exact_value _ _ _).mp cs) rd keep

theorem recover_actual {R : V → V → Prop}
    (cs : ValueCS R wordValue densePut) {n} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (f : ℕ)
    (hf : ∀ i, v i < f) (e : V) :
    R (code p v f) e ↔ V ⊧/(fun i => znth e (v i : V)) p :=
  actual_code_disquotation ((exact_value _ _ _).mp cs) p v f hf e

#print axioms recover_disquotation
#print axioms recover_actual
#print axioms exact_value
end IndependentR4.OriginalCS
