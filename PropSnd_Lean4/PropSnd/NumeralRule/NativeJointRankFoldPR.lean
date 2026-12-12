import PropSnd.NumeralRule.NativeOpenRankMonoPR
import PropSnd.NumeralRule.FinitePAProofEmpty

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

/-- The recursive register contains the derivation code itself.  A successor
receives a pair of the input parameters followed by that register. -/
def rankProofFoldP (init next : Program) : Program :=
  .recN init (.call next (.pair (.pair Program.k Program.par) Program.acc))

theorem rankProofFoldP_primrec (init next : Program) : Primrec (Native.run (rankProofFoldP init next)) :=
  Native.run_primrec _

theorem rankProofFoldP_succ (init next : Program) (i K : V) :
    (rankProofFoldP init next).eval ⟪i+1,K⟫ =
      next.eval ⟪⟪i,K⟫,(rankProofFoldP init next).eval ⟪i,K⟫⟫ := by
  simp [rankProofFoldP,Program.eval_rec_succ,Program.k,Program.acc,Program.par]

/-- PA induction on the *checker comparison*, including all nonstandard ranks.
No semantic or proof-existence predicate is used to define the register. -/
theorem rankProofFoldP_checked (init next target : Program) (K : V)
    (hz : Proof 0 (init.eval K) (target.eval ⟪0,K⟫))
    (hs : ∀ i d : V, Proof 0 d (target.eval ⟪i,K⟫) →
      Proof 0 (next.eval ⟪⟪i,K⟫,d⟫) (target.eval ⟪i+1,K⟫)) (i : V) :
    Proof 0 ((rankProofFoldP init next).eval ⟪i,K⟫) (target.eval ⟪i,K⟫) := by
  rw [proof_empty]
  induction i using paInd
  · let f := rankProofFoldP init next
    have defin (p : Program) : Language.DefinableFunction₁ ℒₒᵣ (p.eval : V → V) :=
      FirstOrder.DefinedFunction.to_definable (φ := p.graph.val) ⟨(p.impl (V:=V)).spec.df⟩
    have arg : Language.DefinableFunction₁ ℒₒᵣ (fun j : V => ⟪j,K⟫) := by arith_def
    have applied (p : Program) : Language.DefinableFunction₁ ℒₒᵣ (fun j : V => p.eval ⟪j,K⟫) := by
      letI := defin p
      exact Language.DefinableFunction₁.comp (F := p.eval) arg
    exact Language.DefinableRel.comp (P := PA.Proof) (applied f) (applied target)
  case z =>
    simpa [rankProofFoldP] using (proof_empty _ _).mp hz
  case step j ih =>
    rw [rankProofFoldP_succ]
    exact (proof_empty _ _).mp (hs j _ ((proof_empty _ _).mpr ih))

end
end PropSnd.NumeralRule.NativeJointTerminal

