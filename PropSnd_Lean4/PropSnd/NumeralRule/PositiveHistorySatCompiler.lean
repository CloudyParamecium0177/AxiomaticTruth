import PropSnd.NumeralRule.PositiveHistorySatGraphs
import PropSnd.Witness.Generator
import PropSnd.Arithmetic.Theory

/-! A primitive-recursive generator of *codes of formulas*: the depth
input is internal, not an external Nat recursion of interpreted truths.
The source formula is called by binding its existing input slots rather
than substituting an open graph term into a potentially nonstandard code. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
set_option maxHeartbeats 2000000
open private cons_eval from PropSnd.Witness.Generator

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def cst := Program.constant
private def named (i : ℕ) : Program := .varTerm (cst i)
private def bindSome (i : ℕ) (b : Program) : Program := .exQ (cst i) b
private def bindAll (i : ℕ) (b : Program) : Program := .allQ (cst i) b
private noncomputable def graphQuote {n : ℕ} (args : Fin n → Program)
    (φ : Semisentence ℒₒᵣ n) : Program := qfP 10 args φ

/-- Apply the code in f, whose only free slots are 0 and 1, to slots g,b
of the containing template. These slots are chosen outside 0,1. -/
def applyAssignP (f : Program) (g b : ℕ) : Program :=
  bindSome 0 (.conj (.eqn (named 0) (named g))
    (bindSome 1 (.conj (.eqn (named 1) (named b)) f)))

noncomputable def satBaseP : Program :=
  .conj (graphQuote ![named 0,named 1,.zero] depthGuardDef)
    (graphQuote ![named 0,named 1] eqAtDef)

noncomputable def satNegP (prev : Program) : Program :=
  bindSome 2 (bindSome 3
    (.conj (graphQuote ![named 0,named 2] negShapeDef)
      (.conj (graphQuote ![named 0,named 1,named 2,named 3] childAssignDef)
        (.neg (applyAssignP prev 2 3)))))

noncomputable def satAndP (prev : Program) : Program :=
  bindSome 2 (bindSome 3 (bindSome 4 (bindSome 5
    (.conj (graphQuote ![named 0,named 2,named 3] andShapeDef)
      (.conj (graphQuote ![named 0,named 1,named 2,named 4] childAssignDef)
        (.conj (graphQuote ![named 0,named 1,named 3,named 5] childAssignDef)
          (.conj (applyAssignP prev 2 4) (applyAssignP prev 3 5))))))))

/-- Uses all internal numbers as witness values. The child assignment
updates the bound name and is then restricted to the child's actual FV. -/
noncomputable def satAllP (prev : Program) : Program :=
  bindSome 2 (bindSome 3
    (.conj (graphQuote ![named 0,named 2,named 3] allShapeDef)
      (bindAll 4 (bindSome 5
        (.conj (graphQuote ![named 0,named 1,named 2,named 4,named 3,named 5] boundAssignDef)
          (applyAssignP prev 3 5))))))

noncomputable def satStep : Program :=
  .conj (graphQuote ![named 0,named 1,.num (.plus Program.k .one)] depthGuardDef)
    (.disj (graphQuote ![named 0,named 1] eqAtDef)
      (.disj (satNegP Program.acc)
        (.disj (satAndP Program.acc) (satAllP Program.acc))))

noncomputable def satCompilerP : Program :=
  .loop .arg .zero satBaseP satStep

noncomputable def satCode (d : V) : V := satCompilerP.eval d

@[simp] theorem satCode_zero : satCode (0:V) = satBaseP.eval (0:V) := by
  simp [satCode,satCompilerP,Program.loop]

theorem satCode_succ (d : V) :
    satCode (d+1) = satStep.eval ⟪d,⟪satCode d,0⟫⟫ := by
  simp [satCode,satCompilerP,Program.loop]

/-- C_c(w) requires a sentence and plugs the empty assignment into Sat_c.
It leaves the primary free name w=0 untouched. -/
noncomputable def localSatP : Program :=
  .conj (graphQuote ![named 0] sentenceDef)
    (bindSome 1 (.conj (.eqn (named 1) .zero) (.call satCompilerP .arg)))

noncomputable def localSatCode (d : V) : V := localSatP.eval d

noncomputable def localSatInstanceP : Program :=
  .replace .zero (.num (.snd .arg)) (.call localSatP (.fst .arg))

theorem localSatInstance_exact (d w : V) :
    localSatInstanceP.eval ⟪d,w⟫ = replace 0 (num w) (localSatCode d) := by
  simp [localSatInstanceP,localSatCode]

theorem localSatP_primrec : Primrec (Native.run localSatP) := Native.run_primrec _

theorem localSatInstanceP_primrec : Primrec (Native.run localSatInstanceP) := Native.run_primrec _

end PropSnd.NumeralRule.PositiveHistory
