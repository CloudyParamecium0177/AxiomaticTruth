import PropSnd.NumeralRule.PositiveHistoryNegativeReabstract
import PropSnd.NumeralRule.PositiveHistoryPositiveChecker

/-! The exact guarded transfer matrix for the fresh-rule branch of
positive introspection. The queried predecessor is not evaluated by a
fixed formula; its literal internal code is retained as the consequent. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def positiveInstanceMatrix (m P : V) : V :=
  allQ 0 (imp (qf 3 ![variableTerm 0,num m,variableTerm 1] instanceGraph) P)

open private bname_ne from PropSnd.Witness.Generator in
theorem positiveInstanceMatrix_instance {P : V} (hp : Only 0 P) (m x : V) :
    replace 1 (num x) (positiveInstanceMatrix m P) =
      allQ 0 (imp (qf 3 ![variableTerm 0,num m,num x] instanceGraph) P) := by
  rw [positiveInstanceMatrix,sub_allQ,if_neg (_root_.zero_ne_one : (0:V) ≠ 1),sub_imp,
    hp 1 (num x) Arithmetic.one_ne_zero,replace_qf_slot 3
      (fun n => by simpa using bname_ne (V:=V) 1 (by decide) n)]
  have ev : (fun j => replaceTerm 1 (num x) (![variableTerm 0,num m,variableTerm 1] j)) =
      ![variableTerm 0,num m,num x] := by
    funext j
    fin_cases j <;> simp [_root_.zero_ne_one]
  rw [ev]

open private bname_ne from PropSnd.Witness.Generator in
theorem positiveInstanceMatrix_only {P : V} (hp : Only 0 P) (m : V) :
    Only 1 (positiveInstanceMatrix m P) := by
  intro z r hz
  unfold positiveInstanceMatrix
  rw [sub_allQ]
  by_cases hz0 : (0:V) = z
  · simp [hz0]
  rw [if_neg hz0,sub_imp,hp z r (Ne.symm hz0)]
  congr 2
  apply replace_qf_fixed
  intro j
  fin_cases j <;> simp [hz0,Ne.symm hz]

theorem positiveInstanceMatrix_wrapped {P : V} (hp : Only 0 P) (m : V) :
    Sent (allQ 0 (rejectReabstract (positiveInstanceMatrix m P))) :=
  sent_all (rejectReabstract_only (positiveInstanceMatrix_only hp m))

end
end PropSnd.NumeralRule.PositiveHistory
