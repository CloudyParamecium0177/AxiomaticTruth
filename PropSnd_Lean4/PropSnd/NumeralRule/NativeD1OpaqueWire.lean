import PropSnd.NumeralRule.NativeD1StageWire
import PropSnd.NumeralRule.NativeOpaqueD1Family

/-! A certified wire for the old opaque diagonal biconditional itself.
The wire returns literal old syntax, not just an extensionally equivalent
sentence. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (Circuit seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold

open NativeStagePair PropSnd.Witness PropSnd.Arithmetic.Code NativeLobOpaqueDiagonal
open NativeOpaqueCircuit (qfCircuit)

def leftW := circuit Circuit.left
def rightW := circuit Circuit.right
def zeroW := circuit (Circuit.cnst 0)
def pairW (p q : Wire) := comp p q (circuit pairCircuit)
def projW (p : Wire) (right : Bool) := comp p p (get false right)
def stageAtW (base : Semisentence ℒₒᵣ 2) (w : Wire) :=
  comp leftW (pairW rightW w) (stageWire base)

theorem leftW_exact (a b : V) : leftW.value.eval ⟪a,b⟫ = a := by
  simp [leftW,circuit_val,Circuit.program]
theorem rightW_exact (a b : V) : rightW.value.eval ⟪a,b⟫ = b := by
  simp [rightW,circuit_val,Circuit.program]
theorem zeroW_exact (a b : V) : zeroW.value.eval ⟪a,b⟫ = 0 := by
  simp [zeroW,circuit_val,Circuit.program]
theorem pairW_exact (p q : Wire) (a b : V) :
    (pairW p q).value.eval ⟪a,b⟫ = ⟪p.value.eval ⟪a,b⟫,q.value.eval ⟪a,b⟫⟫ := by
  rw [pairW,comp_eval,circuit_val,pair_val]
theorem projW_exact (p : Wire) (right : Bool) (a b : V) :
    (projW p right).value.eval ⟪a,b⟫ =
      if right then π₂ (p.value.eval ⟪a,b⟫) else π₁ (p.value.eval ⟪a,b⟫) := by
  rw [projW,comp_eval,get_val]; simp
theorem stageAtW_exact (base : Semisentence ℒₒᵣ 2) (w : Wire) (i K : V) :
    (stageAtW base w).value.eval ⟪i,K⟫ =
      ⟪Internal.template base i K,Internal.atCode base i K (w.value.eval ⟪i,K⟫)⟫ := by
  rw [stageAtW,comp_eval,leftW_exact,pairW_exact,rightW_exact,stageWire_exact]

def templateW (base : Semisentence ℒₒᵣ 2) := projW (stageAtW base zeroW) false
def atW (base : Semisentence ℒₒᵣ 2) (w : Wire) := projW (stageAtW base w) true

theorem templateW_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (templateW base).value.eval ⟪i,K⟫ = Internal.template base i K := by
  simp only [templateW,projW_exact,stageAtW_exact,Bool.false_eq_true,if_false,pi₁_pair]

theorem atW_exact (base : Semisentence ℒₒᵣ 2) (w : Wire) (i K : V) :
    (atW base w).value.eval ⟪i,K⟫ = Internal.atCode base i K (w.value.eval ⟪i,K⟫) := by
  simp only [atW,projW_exact,stageAtW_exact,if_true,pi₂_pair]

def guardCircuit : Circuit :=
  qfCircuit 4 ![(Circuit.cnst 0).varCode,(Circuit.cnst 1).varCode,(Circuit.cnst 2).varCode] opaqueGraph

attribute [local irreducible] opaqueGraph wrapCircuit

theorem guardCircuit_exact (i K : V) :
    guardCircuit.program.eval ⟪i,K⟫ = (opaqueGuardCode : V) := by
  rw [guardCircuit,NativeOpaqueCircuit.qfCircuit_program,eval_qfP,opaqueGuardCode]
  congr 1
  funext j
  fin_cases j <;> simp [Circuit.varCode,Circuit.program,Program.tag,Code.variableTerm]

def diagW (base : Semisentence ℒₒᵣ 2) : Wire :=
  comp (circuit guardCircuit) (templateW base) (circuit wrapCircuit)

theorem diagW_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (diagW base).value.eval ⟪i,K⟫ = opaqueDiag base i K := by
  rw [diagW,comp_eval,circuit_val,circuit_val,guardCircuit_exact,templateW_exact,wrapCircuit_exact]
  rfl

def impCircuit : Circuit := Circuit.left.impCode Circuit.right
def impW (p q : Wire) := comp p q (circuit impCircuit)
def negW (p : Wire) := comp p p (circuit Circuit.left.negCode)
def andW (p q : Wire) := comp p q (circuit (Circuit.left.andCode Circuit.right))
def iffW (p q : Wire) := andW (impW p q) (impW q p)

theorem impW_exact (p q : Wire) (i K : V) :
    (impW p q).value.eval ⟪i,K⟫ = imp (p.value.eval ⟪i,K⟫) (q.value.eval ⟪i,K⟫) := by
  rw [impW,comp_eval,circuit_val]
  simp [impCircuit,Circuit.impCode,Circuit.andCode,Circuit.negCode,Circuit.program,
    Code.conn,Sequent.Connectives.imp,Code.and,Code.neg,Program.tag]

theorem negW_exact (p : Wire) (i K : V) :
    (negW p).value.eval ⟪i,K⟫ = Code.neg (p.value.eval ⟪i,K⟫) := by
  rw [negW,comp_eval,circuit_val]
  simp [Circuit.negCode,Circuit.program,Code.neg,Program.tag]

theorem andW_exact (p q : Wire) (i K : V) :
    (andW p q).value.eval ⟪i,K⟫ = Code.and (p.value.eval ⟪i,K⟫) (q.value.eval ⟪i,K⟫) := by
  rw [andW,comp_eval,circuit_val]
  simp [Circuit.andCode,Circuit.program,Code.and,Program.tag]

theorem iffW_exact (p q : Wire) (i K : V) :
    (iffW p q).value.eval ⟪i,K⟫ = iffCode (p.value.eval ⟪i,K⟫) (q.value.eval ⟪i,K⟫) := by
  rw [iffW,andW_exact,impW_exact,impW_exact]
  rfl

def oldW (base : Semisentence ℒₒᵣ 2) := iffW (diagW base) (negW (atW base (diagW base)))

theorem oldW_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (oldW base).value.eval ⟪i,K⟫ = oldDiagonal base i K := by
  rw [oldW,iffW_exact,negW_exact,atW_exact,diagW_exact]
  rfl

theorem oldW_checked (base : Semisentence ℒₒᵣ 2) (i K : V) :
    Proof 0 ((oldW base).certificate.eval ⟪i,K⟫)
      (at3 (oldW base).relation (oldDiagonal base i K) i K).val := by
  rw [←oldW_exact]
  exact (oldW base).checked i K

end
end PropSnd.NumeralRule.NativeD1Wire
