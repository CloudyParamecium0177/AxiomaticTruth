import PropSnd.NumeralRule.NativeOpaqueCircuitArithmetic
import PropSnd.Witness.Generator

/-! Fixed formula quotation as a finite expression circuit. The expression is
fixed externally, but it has two computational inputs with no size bound, and
the pre-existing checked circuit certificate computes its exact old code. -/
namespace PropSnd.NumeralRule.NativeOpaqueCircuit
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

def Circuit.varCode (c : Circuit) := c.tag 1
def Circuit.succCode (c : Circuit) := c.tag 2
def Circuit.addCode (p q : Circuit) := (p.pair q).tag 3
def Circuit.mulCode (p q : Circuit) := (p.pair q).tag 4
def Circuit.eqCode (p q : Circuit) := (p.pair q).tag 0
def Circuit.negCode (c : Circuit) := c.tag 1
def Circuit.andCode (p q : Circuit) := (p.pair q).tag 2
def Circuit.allCode (v b : Circuit) := (v.pair b).tag 3
def Circuit.orCode (p q : Circuit) := (p.negCode.andCode q.negCode).negCode
def Circuit.impCode (p q : Circuit) := (p.andCode q.negCode).negCode
def Circuit.exCode (v b : Circuit) := (v.allCode b.negCode).negCode
def Circuit.ltCode (v p q : Circuit) :=
  v.exCode (((v.varCode.succCode).addCode p).eqCode q)

def qtCircuit (a : Fin n → Circuit) : Semiterm ℒₒᵣ Empty n → Circuit
  | #i => a i
  | &x => x.elim
  | .func .zero _ => .cnst 0
  | .func .one _ => (.cnst 0 : Circuit).succCode
  | .func .add v => (qtCircuit a (v 0)).addCode (qtCircuit a (v 1))
  | .func .mul v => (qtCircuit a (v 0)).mulCode (qtCircuit a (v 1))

def qfCircuit (b : ℕ) : {n : ℕ} → (Fin n → Circuit) → Semisentence ℒₒᵣ n → Circuit
  | _, _, .verum => (.cnst 0 : Circuit).eqCode (.cnst 0)
  | _, _, .falsum => ((.cnst 0 : Circuit).eqCode (.cnst 0)).negCode
  | _, a, .rel .eq v => (qtCircuit a (v 0)).eqCode (qtCircuit a (v 1))
  | n, a, .rel .lt v => (.cnst (b+n) : Circuit).ltCode (qtCircuit a (v 0)) (qtCircuit a (v 1))
  | _, a, .nrel .eq v => ((qtCircuit a (v 0)).eqCode (qtCircuit a (v 1))).negCode
  | n, a, .nrel .lt v => ((.cnst (b+n) : Circuit).ltCode (qtCircuit a (v 0)) (qtCircuit a (v 1))).negCode
  | _, a, .and p q => (qfCircuit b a p).andCode (qfCircuit b a q)
  | _, a, .or p q => (qfCircuit b a p).orCode (qfCircuit b a q)
  | n, a, .all p => (.cnst (b+n) : Circuit).allCode
      (qfCircuit b ((Circuit.cnst (b+n)).varCode :> a) p)
  | n, a, .ex p => (.cnst (b+n) : Circuit).exCode
      (qfCircuit b ((Circuit.cnst (b+n)).varCode :> a) p)

theorem qtCircuit_program (a : Fin n → Circuit) : ∀ t : Semiterm ℒₒᵣ Empty n,
    (qtCircuit a t).program = qtP (fun i => (a i).program) t
  | #i => rfl
  | &e => e.elim
  | .func .zero _ => rfl
  | .func .one _ => rfl
  | .func .add v => by
    simp [qtCircuit,qtP,Circuit.addCode,Circuit.program,Program.addTerm,
      qtCircuit_program a (v 0),qtCircuit_program a (v 1)]
  | .func .mul v => by
    simp [qtCircuit,qtP,Circuit.mulCode,Circuit.program,Program.mulTerm,
      qtCircuit_program a (v 0),qtCircuit_program a (v 1)]

private theorem cons_program (v : Circuit) (a : Fin n → Circuit) :
    (fun i => ((v :> a) i).program) = v.program :> fun i => (a i).program := by
  funext i
  cases i using Fin.cases
  · rfl
  · rfl

theorem qfCircuit_program (b : ℕ) : ∀ {n : ℕ} (a : Fin n → Circuit) (p : Semisentence ℒₒᵣ n),
    (qfCircuit b a p).program = qfP b (fun i => (a i).program) p
  | _, _, .verum => rfl
  | _, _, .falsum => rfl
  | _, a, .rel .eq v => by
    simp [qfCircuit,qfP,Circuit.eqCode,Circuit.program,Program.eqn,qtCircuit_program]
  | _, a, .nrel .eq v => by
    simp [qfCircuit,qfP,Circuit.negCode,Circuit.eqCode,Circuit.program,Program.eqn,Program.neg,qtCircuit_program]
  | _, a, .rel .lt v => by
    simp [qfCircuit,qfP,qltP,Circuit.ltCode,Circuit.exCode,Circuit.eqCode,Circuit.addCode,
      Circuit.succCode,Circuit.varCode,Circuit.allCode,Circuit.negCode,Circuit.program,
      Program.exQ,Program.eqn,Program.addTerm,Program.succTerm,Program.varTerm,Program.allQ,Program.neg,
      qtCircuit_program]
  | _, a, .nrel .lt v => by
    simp [qfCircuit,qfP,qltP,Circuit.ltCode,Circuit.exCode,Circuit.eqCode,Circuit.addCode,
      Circuit.succCode,Circuit.varCode,Circuit.allCode,Circuit.negCode,Circuit.program,
      Program.exQ,Program.eqn,Program.addTerm,Program.succTerm,Program.varTerm,Program.allQ,Program.neg,
      qtCircuit_program]
  | _, a, .and p q => by
    simp [qfCircuit,qfP,Circuit.andCode,Circuit.program,Program.conj,
      qfCircuit_program b a p,qfCircuit_program b a q]
  | _, a, .or p q => by
    simp [qfCircuit,qfP,Circuit.orCode,Circuit.andCode,Circuit.negCode,Circuit.program,
      Program.disj,Program.conj,Program.neg,qfCircuit_program b a p,qfCircuit_program b a q]
  | n, a, .all p => by
    simp only [qfCircuit,qfP,Circuit.allCode,Circuit.program,Program.allQ]
    rw [qfCircuit_program b ((Circuit.cnst (b+n)).varCode :> a) p,cons_program]
    rfl
  | n, a, .ex p => by
    simp only [qfCircuit,qfP,Circuit.exCode,Circuit.allCode,Circuit.negCode,Circuit.program,
      Program.exQ,Program.allQ,Program.neg]
    rw [qfCircuit_program b ((Circuit.cnst (b+n)).varCode :> a) p,cons_program]
    rfl

end PropSnd.NumeralRule.NativeOpaqueCircuit
