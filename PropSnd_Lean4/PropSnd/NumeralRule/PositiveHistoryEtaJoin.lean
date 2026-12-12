import PropSnd.NumeralRule.PositiveHistoryEtaArgument
import PropSnd.NumeralRule.PositiveHistoryCode
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 1024
set_option maxHeartbeats 140000
set_option allowUnsafeReducibility true
attribute [local irreducible] vectorNamedProvability historyPositiveP Parity.sigmaProgram Program.eval

/-- The actual fixed arithmetic B compiler on input (p,z,s). Its majorant
graph is used as syntax, not as a computed value. -/
noncomputable def historyBranchP (A : Semisentence ℒₒᵣ 4) : Program :=
  .call (historyPositiveP vectorNamedProvability A) historyBranchArgP

theorem historyBranchP_exact (A : Semisentence ℒₒᵣ 4) (p z s : V) :
    (historyBranchP A).eval ⟪p,⟪z,s⟫⟫ =
      historyPositiveCode vectorNamedProvability A s p (Code.neg (Code.eqn 0 0))
        (historySeed p z) (historySeedBound p z) := by
  exact (Program.eval_call (historyPositiveP vectorNamedProvability A) historyBranchArgP (⟪p,⟪z,s⟫⟫ : V)).trans
    (congrArg (fun v : V => (historyPositiveP vectorNamedProvability A).eval v)
      (historyBranchArgP_exact p z s))

theorem historyBranchP_sent (A : Semisentence ℒₒᵣ 4) (p z s : V) :
    Sent ((historyBranchP A).eval ⟪p,⟪z,s⟫⟫) := by
  rw [historyBranchP_exact]
  exact historyPositiveCode_sent _ _ _ _ _ _ _

theorem historyBranchP_truth {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (A : Semisentence ℒₒᵣ 4) (p z s : V) (hp : p ≤ s) :
    U ((historyBranchP A).eval ⟪p,⟪z,s⟫⟫) ↔
      Semiformula.Eval (expanded U) ![s,p,Code.neg (Code.eqn 0 0),historySeed p z,historySeedBound p z]
        Empty.elim (historyPositive vectorNamedProvability A) := by
  exact (Iff.of_eq (congrArg U (historyBranchP_exact A p z s))).trans
    (historyPositiveCode_truth cl θ vectorNamedProvability A s p (Code.neg (Code.eqn 0 0))
      (historySeed p z) (historySeedBound p z) hp)

noncomputable def etaActual (test : Program) (A : Semisentence ℒₒᵣ 4) : Program :=
  etaWithVectorSigma test (historyBranchP A)

theorem etaActual_primrec (test : Program) (A : Semisentence ℒₒᵣ 4) :
    Primrec (Native.run (etaActual test A)) :=
  etaWithVectorSigma_primrec _ _

theorem etaActual_sent (test : Program) (A : Semisentence ℒₒᵣ 4) {s : V} (hs : Sent s) :
    Sent ((etaActual test A).eval s) :=
  etaWithVectorSigma_sent test (historyBranchP A) s hs (fun p z _ => historyBranchP_sent A p z s)


theorem etaActual_fixed (test : Program) (A : Semisentence ℒₒᵣ 4) (s : V)
    (h : ¬ (Sent s ∧ (BoundedCutoff.active test).eval s = 1)) :
    (etaActual test A).eval s = s :=
  etaProgram_fixed test vectorSigmaOneP (historyBranchP A) s h

/-- For the actual coherent vector checker, the selected branch really
runs the arithmetic sentence expressing the implemented positive-history
test. Neither arithmetic coverage nor the majorant graph's totality is
used in this syntax/meaning identity. -/
theorem truth_etaActual_active {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (test : Program) (A : Semisentence ℒₒᵣ 4)
    (p z s : V) (hs : Sent s) (hp : (BoundedCutoff.inclusive test).eval s = p+1)
    (chosen : CanonicalSignTable p z ∧ U (signedPrefix p z))
    (unique : ∀ y, CanonicalSignTable p y ∧ U (signedPrefix p y) → y = z) :
    U ((etaActual test A).eval s) ↔
      (U (vectorSigma p z 1) ∧ Semiformula.Eval (expanded U)
        ![s,p,Code.neg (Code.eqn 0 0),historySeed p z,historySeedBound p z] Empty.elim
        (historyPositive vectorNamedProvability A)) ∨
        (¬ U (vectorSigma p z 1) ∧ U s) := by
  change U ((etaProgram test vectorSigmaOneP (historyBranchP A)).eval s) ↔ _
  have H := truth_etaProgram_active cl θ test vectorSigmaOneP (historyBranchP A) p s z hs hp
    (fun y _ => (vectorSigmaOneP_exact p y).symm ▸ vectorSigma_sent p y 1)
    (fun y _ => historyBranchP_sent A p y s) chosen unique
  rw [vectorSigmaOneP_exact] at H
  exact H.trans (or_congr
    (and_congr Iff.rfl (historyBranchP_truth cl θ A p z s ((BoundedCutoff.inclusive_least test s p).mp hp).1))
    Iff.rfl)

end PropSnd.NumeralRule.PositiveHistory
