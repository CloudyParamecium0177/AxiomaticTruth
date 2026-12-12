import PropSnd.NumeralRule.NativeQuoteCircuit
import PropSnd.NumeralRule.NativeStagePairProgram

namespace PropSnd.NumeralRule.NativeStagePair
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness
open NativeOpaqueCircuit
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 400000

def zeroCircuit (base : Semisentence ℒₒᵣ 2) : Circuit :=
  (qfCircuit 3 ![Circuit.left.num,(Circuit.cnst 0).varCode] (stage base 0)).pair
    (qfCircuit 3 ![Circuit.left.num,Circuit.right.num] (stage base 0))

def terminalOpenCircuit (base : Semisentence ℒₒᵣ 2) : Circuit :=
  qfCircuit 3 ![Circuit.left.num,(Circuit.cnst 0).varCode,(Circuit.cnst 1).varCode]
    (Internal.terminal base)

def terminalClosedCircuit (base : Semisentence ℒₒᵣ 2) : Circuit :=
  qfCircuit 3 ![Circuit.left.num,Circuit.right.num,(Circuit.cnst 1).varCode]
    (Internal.terminal base)

def inheritedCircuit : Circuit :=
  (Circuit.cnst 0).allCode
    ((qfCircuit 3 ![(Circuit.cnst 1).varCode,(Circuit.cnst 0).varCode] Internal.inRange).impCode
      Circuit.left)

def branchCircuit : Circuit :=
  (Circuit.cnst 1).exCode (Circuit.left.andCode Circuit.right)

def mergeCircuit : Circuit := Circuit.left.orCode Circuit.right

def pairCircuit : Circuit := Circuit.left.pair Circuit.right

open private seed from PropSnd.NumeralRule.NativeStagePairProgram in
theorem zeroCircuit_program (base : Semisentence ℒₒᵣ 2) :
    (zeroCircuit base).program = seed base := by
  unfold zeroCircuit seed
  simp only [Circuit.program,qfCircuit_program]
  have e₀ : (fun j : Fin 2 => (![Circuit.left.num,(Circuit.cnst 0).varCode] j).program) =
      ![Program.num (.fst .arg),Program.varTerm .zero] := by
    funext j; fin_cases j <;> rfl
  have e₁ : (fun j : Fin 2 => (![Circuit.left.num,Circuit.right.num] j).program) =
      ![Program.num (.fst .arg),Program.num (.snd .arg)] := by
    funext j; fin_cases j <;> rfl
  rw [e₀,e₁]

theorem terminalOpen_exact (base : Semisentence ℒₒᵣ 2) (K w : V) :
    (terminalOpenCircuit base).program.eval ⟪K,w⟫ =
      qf 3 ![num K,variableTerm 0,variableTerm 1] (Internal.terminal base) := by
  rw [terminalOpenCircuit,qfCircuit_program,eval_qfP]
  congr 1
  funext j
  fin_cases j <;> simp [Circuit.varCode,Circuit.program,Program.tag,Code.variableTerm]

theorem terminalClosed_exact (base : Semisentence ℒₒᵣ 2) (K w : V) :
    (terminalClosedCircuit base).program.eval ⟪K,w⟫ =
      qf 3 ![num K,num w,variableTerm 1] (Internal.terminal base) := by
  rw [terminalClosedCircuit,qfCircuit_program,eval_qfP]
  congr 1
  funext j
  fin_cases j <;> simp [Circuit.varCode,Circuit.program,Program.tag,Code.variableTerm]

theorem inherited_exact (b dummy : V) :
    inheritedCircuit.program.eval ⟪b,dummy⟫ =
      allQ 0 (imp (qf 3 ![variableTerm 1,variableTerm 0] Internal.inRange) b) := by
  have R :
      (qfCircuit 3 ![(Circuit.cnst 1).varCode,(Circuit.cnst 0).varCode] Internal.inRange).program.eval
        ⟪b,dummy⟫ = qf 3 ![variableTerm 1,variableTerm 0] Internal.inRange := by
    rw [qfCircuit_program, eval_qfP]
    congr 1
    funext j
    fin_cases j <;> simp [Circuit.varCode,Circuit.program,Program.tag,Code.variableTerm]
  change (Program.allQ (.constant 0)
    (Program.imp (qfCircuit 3 ![(Circuit.cnst 1).varCode,(Circuit.cnst 0).varCode]
      Internal.inRange).program (.fst .arg))).eval ⟪b,dummy⟫ = _
  simp [R]

theorem branch_exact (a h : V) :
    branchCircuit.program.eval ⟪a,h⟫ = exQ 1 (Code.and a h) := by
  simp [branchCircuit,Circuit.exCode,Circuit.allCode,Circuit.andCode,Circuit.negCode,
    Circuit.program,exQ,Code.allQ,Code.and,Code.neg,Program.tag]

theorem merge_exact (a h : V) : mergeCircuit.program.eval ⟪a,h⟫ = Code.or a h := by
  simp [mergeCircuit,Circuit.orCode,Circuit.andCode,Circuit.negCode,Circuit.program,
    Code.or,Code.conn,Sequent.Connectives.or,Code.and,Code.neg,Program.tag]

end
end PropSnd.NumeralRule.NativeStagePair
