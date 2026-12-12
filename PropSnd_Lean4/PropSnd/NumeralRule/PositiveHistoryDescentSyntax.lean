import PropSnd.NumeralRule.PositiveHistoryBadRankCode
import PropSnd.NumeralRule.PositiveHistorySourceAtom

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def descentDecodeGraph : Semisentence ℒₒᵣ 5 :=
  “u a m' w' m. !pairDef u a m' ∧ !instanceGraph w' m a”

theorem descentDecodeGraph_read (u a m' w' m : V) :
    Semiformula.Evalbm V ![u,a,m',w',m] descentDecodeGraph ↔
      u = ⟪a,m'⟫ ∧ w' = replace 0 (num a) m := by
  simp [descentDecodeGraph]

noncomputable def descentGuard (m : V) : V :=
  qf 5 ![variableTerm 1,variableTerm 0,variableTerm 2,variableTerm 3,num m] descentDecodeGraph

noncomputable def descentTerminal (K : V) : V :=
  qf 5 ![num K,variableTerm 3,variableTerm 2] (Internal.terminal vectorNamedProvability)

noncomputable def descentRange : V :=
  qf 5 ![variableTerm 2,variableTerm 0] Internal.inRange

noncomputable def descentMatrix (K i m : V) : V :=
  exQ 0 (exQ 2 (exQ 3 (Code.and (descentGuard m)
    (Code.and (Code.neg m) (Code.and (descentTerminal K)
      (allQ 0 (imp descentRange (Internal.template vectorNamedProvability i K))))))))

set_option allowUnsafeReducibility true
attribute [local irreducible] qf vectorNamedProvability Internal.template

private theorem replace_qf_five_fixed {x r : V} {n : ℕ} {a : Fin n → V}
    (h : ∀ i, replaceTerm x r (a i) = a i) (φ : Semisentence ℒₒᵣ n) :
    replace x r (qf 5 a φ) = qf 5 a φ := by
  rw [replace_qf 5 x r a φ (fun _ _ _ => h),funext h]

set_option linter.unusedSimpArgs false in
theorem descentMatrix_only (K i m : V) (hM : Only 0 m) : Only 1 (descentMatrix K i m) := by
  intro x r hx
  by_cases h0 : (0:V)=x
  · simp only [descentMatrix,sub_ex,if_pos h0]
  by_cases h2 : (2:V)=x
  · simp only [descentMatrix,sub_ex,if_neg h0,if_pos h2]
  by_cases h3 : (3:V)=x
  · simp only [descentMatrix,sub_ex,if_neg h0,if_neg h2,if_pos h3]
  rw [descentMatrix,sub_ex,if_neg h0,sub_ex,if_neg h2,sub_ex,if_neg h3]
  simp only [sub_and,Code.sub_neg,sub_allQ,if_neg h0,sub_imp]
  have guard : replace x r (descentGuard m) = descentGuard m := by
    unfold descentGuard
    apply replace_qf_five_fixed
    intro j
    match j with
    | ⟨0,_⟩ => change replaceTerm x r (variableTerm 1) = variableTerm (1:V); rw [sub_variableTerm,if_neg hx.symm]
    | ⟨1,_⟩ => change replaceTerm x r (variableTerm 0) = variableTerm (0:V); rw [sub_variableTerm,if_neg h0]
    | ⟨2,_⟩ => change replaceTerm x r (variableTerm 2) = variableTerm (2:V); rw [sub_variableTerm,if_neg h2]
    | ⟨3,_⟩ => change replaceTerm x r (variableTerm 3) = variableTerm (3:V); rw [sub_variableTerm,if_neg h3]
    | ⟨4,_⟩ => exact num_closed m x r
  have term : replace x r (descentTerminal K) = descentTerminal K := by
    unfold descentTerminal
    apply replace_qf_five_fixed
    intro j
    match j with
    | ⟨0,_⟩ => exact num_closed K x r
    | ⟨1,_⟩ => change replaceTerm x r (variableTerm 3) = variableTerm (3:V); rw [sub_variableTerm,if_neg h3]
    | ⟨2,_⟩ => change replaceTerm x r (variableTerm 2) = variableTerm (2:V); rw [sub_variableTerm,if_neg h2]
  have range : replace x r (descentRange : V) = descentRange := by
    unfold descentRange
    apply replace_qf_five_fixed
    intro j
    match j with
    | ⟨0,_⟩ => change replaceTerm x r (variableTerm 2) = variableTerm (2:V); rw [sub_variableTerm,if_neg h2]
    | ⟨1,_⟩ => change replaceTerm x r (variableTerm 0) = variableTerm (0:V); rw [sub_variableTerm,if_neg h0]
  rw [guard,term,range,hM x r (Ne.symm h0),Internal.only_template vectorNamedProvability K i x r (Ne.symm h0)]

theorem descentRequest_sent (K i m : V) (hM : Only 0 m) :
    Sent (exQ 1 (descentMatrix K i m)) := sent_ex (descentMatrix_only K i m hM)

end PropSnd.NumeralRule.PositiveHistory
