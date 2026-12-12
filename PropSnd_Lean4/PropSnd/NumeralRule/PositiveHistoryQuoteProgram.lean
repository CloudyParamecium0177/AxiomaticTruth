
import PropSnd.NumeralRule.PositiveHistoryLocalInduction
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
open private cons_eval from PropSnd.Witness.Generator
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def qtWithP (a : Fin n → Program) : Semiterm L Empty n → Program
  | #i => a i
  | &x => x.elim
  | .func .zero _ => .zero
  | .func .one _ => Program.succTerm .zero
  | .func .add v => Program.addTerm (qtWithP a (v 0)) (qtWithP a (v 1))
  | .func .mul v => Program.mulTerm (qtWithP a (v 0)) (qtWithP a (v 1))

theorem eval_qtWithP (a : Fin n → Program) (x : V) : ∀ t : Semiterm L Empty n,
    (qtWithP a t).eval x = qtWith (fun i => (a i).eval x) t
  | #i => rfl
  | &e => e.elim
  | .func .zero _ => by simp [qtWithP,qtWith]
  | .func .one _ => by simp [qtWithP,qtWith]
  | .func .add v => by simp [qtWithP,qtWith,eval_qtWithP a x (v 0),eval_qtWithP a x (v 1)]
  | .func .mul v => by simp [qtWithP,qtWith,eval_qtWithP a x (v 0),eval_qtWithP a x (v 1)]

def qfWithP (c : Program) (b : ℕ) : {n : ℕ} → (Fin n → Program) → Semisentence L n → Program
  | _, _, .verum => .eqn .zero .zero
  | _, _, .falsum => .neg (.eqn .zero .zero)
  | _, a, .rel (.inl .eq) v => .eqn (qtWithP a (v 0)) (qtWithP a (v 1))
  | n, a, .rel (.inl .lt) v => qltP (.constant (b+n)) (qtWithP a (v 0)) (qtWithP a (v 1))
  | _, a, .rel (.inr .truth) v => .call sourceAtomP (.pair .zero (.pair c (qtWithP a (v 0))))
  | _, a, .nrel (.inl .eq) v => .neg (.eqn (qtWithP a (v 0)) (qtWithP a (v 1)))
  | n, a, .nrel (.inl .lt) v => .neg (qltP (.constant (b+n)) (qtWithP a (v 0)) (qtWithP a (v 1)))
  | _, a, .nrel (.inr .truth) v => .neg (.call sourceAtomP (.pair .zero (.pair c (qtWithP a (v 0)))))
  | _, a, .and φ ψ => .conj (qfWithP c b a φ) (qfWithP c b a ψ)
  | _, a, .or φ ψ => .disj (qfWithP c b a φ) (qfWithP c b a ψ)
  | n, a, .all φ => .allQ (.constant (b+n)) (qfWithP c b (Program.varTerm (.constant (b+n)) :> a) φ)
  | n, a, .ex φ => .exQ (.constant (b+n)) (qfWithP c b (Program.varTerm (.constant (b+n)) :> a) φ)

theorem eval_qfWithP (c : Program) (b : ℕ) (x : V) :
    ∀ {n : ℕ} (a : Fin n → Program) (φ : Semisentence L n),
    (qfWithP c b a φ).eval x = qfWith (c.eval x) b (fun i => (a i).eval x) φ
  | _, _, .verum => by simp [qfWithP,qfWith]
  | _, _, .falsum => by simp [qfWithP,qfWith]
  | _, a, .rel (.inl .eq) v => by simp [qfWithP,qfWith,eval_qtWithP]
  | _, a, .rel (.inl .lt) v => by simp [qfWithP,qfWith,qltP,qlt,eval_qtWithP]
  | _, a, .rel (.inr .truth) v => by simp [qfWithP,qfWith,sourceAtom,eval_qtWithP]
  | _, a, .nrel (.inl .eq) v => by simp [qfWithP,qfWith,eval_qtWithP]
  | _, a, .nrel (.inl .lt) v => by simp [qfWithP,qfWith,qltP,qlt,eval_qtWithP]
  | _, a, .nrel (.inr .truth) v => by simp [qfWithP,qfWith,sourceAtom,eval_qtWithP]
  | _, a, .and φ ψ => by simp [qfWithP,qfWith,eval_qfWithP c b x a φ,eval_qfWithP c b x a ψ]
  | _, a, .or φ ψ => by simp [qfWithP,qfWith,eval_qfWithP c b x a φ,eval_qfWithP c b x a ψ]
  | _, a, .all φ => by
    simp only [qfWithP,qfWith,interp_allQ,Program.eval_constant,eval_qfWithP c b x _ φ,cons_eval,interp_var]
  | _, a, .ex φ => by
    simp only [qfWithP,qfWith,interp_exQ,Program.eval_constant,eval_qfWithP c b x _ φ,cons_eval,interp_var]

theorem qfWithP_primrec (c : Program) (b : ℕ) (a : Fin n → Program) (φ : Semisentence L n) :
    Primrec (Native.run (qfWithP c b a φ)) := Native.run_primrec _

end PropSnd.NumeralRule.PositiveHistory
