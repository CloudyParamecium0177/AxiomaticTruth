import PropSnd.NumeralRule.NativeMonoIteration
import PropSnd.NumeralRule.NamedFormulaInstantiate
import PropSnd.NumeralRule.NativeProofNumeralSpecialize
namespace PropSnd.NumeralRule.NativeMonoLiteral
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability FinitePAProof NativeDeductionRangeMonotone NativeOpenRankMono
open NativeProofNumeralSpecialize NamedEncode WitnessVectorBase NativeMonoIteration
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev B := vectorNamedProvability
private def payload (i K w : V) := encodeFormula (Internal.atCode B i K w)

theorem literalBody (i K v w : V) :
    let p := rankMatrix B i K
    let q := rankMatrix B i (concat K v)
    ((p ➝ q).subst ![SNum w]).val = encodeFormula
      (Code.imp (Internal.atCode B i K w) (Internal.atCode B i (concat K v) w)) := by
  have e (J : V) : ((rankMatrix B i J).subst ![SNum w]).val = payload i J w :=
    instantiate_encodeFormula 0 w (Internal.template B i J)
  dsimp only
  simp only [Bootstrapping.Semiformula.substs_imp]
  change neg ℒₒᵣ (((rankMatrix B i K).subst ![SNum w]).val) ^⋎
    (((rankMatrix B i (concat K v)).subst ![SNum w]).val) = _
  rw [e,e,encode_imp,(encode_signed _).2.2]
  rfl

/-- Specialize a supplied universally quantified native proof; no assumption
on the syntactic well-formedness of the argument numeral's value w. -/
def instanceState : Program :=
  let t := Program.fst .arg
  let w := Program.fst (.snd .arg)
  let d := Program.snd (.snd .arg)
  .call specializeState (.pair (.pair d (.call target t)) w)

theorem instanceState_checked (i K v w d : V) (h : Proof 0 d (monoTarget i K (concat K v))) :
    let out := instanceState.eval ⟪⟪i,K,v⟫,w,d⟫
    Proof 0 (π₁ out) (encodeFormula (Code.imp (Internal.atCode B i K w)
      (Internal.atCode B i (concat K v) w))) := by
  let a : F V 1 := rankMatrix B i K ➝ rankMatrix B i (concat K v)
  have H := specializeState_checked (K:=(0:V)) (d:=d) w a.isSemiformula_one
    (show Proof 0 d (^∀ a.val) from h)
  have e : substs1 ℒₒᵣ (successorNumeral w) a.val = _ := literalBody i K v w
  have he := H.1.trans e
  simp only [instanceState,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,target_exact]
  exact he ▸ H.2


def literalTarget : Program :=
  let a := Program.fst .arg
  let i := Program.fst a
  let K := Program.fst (.snd a)
  let v := Program.snd (.snd a)
  let w := Program.snd .arg
  let atP := fun k => Program.call (Internal.atProgram B) (.pair i (.pair k w))
  .call encodeFormulaP (.imp (atP K) (atP (.snoc K v)))

theorem literalTarget_exact (i K v w : V) :
    literalTarget.eval ⟪⟪i,K,v⟫,w⟫ = encodeFormula
      (Code.imp (Internal.atCode B i K w) (Internal.atCode B i (concat K v) w)) := by
  simp only [literalTarget,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_snoc,pi₁_pair,pi₂_pair,encodeFormulaP_exact,Code.interp_imp,
    Internal.eval_atProgram]

#print axioms literalTarget_exact

#print axioms literalBody
#print axioms instanceState_checked
end
end PropSnd.NumeralRule.NativeMonoLiteral
