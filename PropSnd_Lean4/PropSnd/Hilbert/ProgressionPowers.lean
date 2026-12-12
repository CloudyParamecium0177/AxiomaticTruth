import PropSnd.Hilbert.ProgressionForward
import PropSnd.Witness.ContextIteration
import PropSnd.Witness.Generator
import Foundation.FirstOrder.Arithmetic.Exponential.Exp

/-! The arithmetic and diagonal transfer used by the powers-of-two variant
of the progression criterion (Paper II, end of §5.3). -/
namespace PropSnd.Hilbert.Progression
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Witness.ContextIteration
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The literal context is x+x, not the same-valued term 2*x. -/
noncomputable def doublingContext : V :=
  Code.add (variableTerm 0) (variableTerm 0)

theorem doubling_only : OnlyVariable (0 : V) doublingContext := by
  intro v r hv
  simp [doublingContext, Ne.symm hv]

noncomputable def doublingCode (n : V) := iter 0 doublingContext n (num 1)

theorem doublingCode_closed (n : V) : ClosedTerm (doublingCode n) :=
  closed_iter _ _ _ doubling_only (num_closed _) _

theorem doublingCode_substitute (j i : V) :
    replaceTerm 0 (doublingCode i) (iter 0 doublingContext j (variableTerm (0 : V))) =
      doublingCode (j+i) :=
  replace_iter_row _ _ _ _ _

theorem doublingCode_value (n : V) : value (doublingCode n) = Exp.exp n := by
  induction n using paInd
  · unfold doublingCode doublingContext; arith_def
  case z => simp [doublingCode]
  case step n ih =>
    change value (iter 0 doublingContext (n+1) (num 1)) = _
    rw [iter_succ]
    simp only [doublingContext, Code.sub_add, sub_variableTerm, if_true, val_add]
    change value (doublingCode n) + value (doublingCode n) = _
    rw [ih, exp_succ, two_mul]

theorem doublingCode_value_strictMono :
    StrictMono (fun n : V => value (doublingCode n)) := by
  intro i j h
  change value (doublingCode i) < value (doublingCode j)
  rw [doublingCode_value, doublingCode_value]
  exact exp_monotone.mpr h

theorem doubling_endpoints (d : V) :
    value (doublingCode d) ≠ value (doublingCode (d+factorial d)) :=
  ne_of_lt (doublingCode_value_strictMono (lt_add_of_pos_right _ (factorial_pos _)))

/-- The use of regularity in the final §5.3 remark: pass from an actual name
to its unary numeral and then from the numeral to a second actual name.
There is no assumption that either name literally is that numeral. -/
theorem GoodAt.transfer {T : V → Prop} {a s t u : V} (g : GoodAt T a)
    (ht : ClosedTerm t) (hu : ClosedTerm u) (hvt : value t = a) (hvu : value u = a)
    (hs : Rows s) :
    T (replace 0 t (fold s (len s))) ↔ T (replace 0 u (fold s (len s))) :=
  (g t s ht hvt hs).trans (g u s hu hvu hs).symm

theorem doubling_transfer {T : V → Prop} (g : ∀ i : V, GoodAt T (Exp.exp i))
    {i s t : V} (hs : Rows s) (ht : ClosedTerm t) (hv : value t = Exp.exp i) :
    T (replace 0 t (fold s (len s))) ↔ T (replace 0 (doublingCode i) (fold s (len s))) :=
  (g i).transfer ht (doublingCode_closed i) hv (doublingCode_value i) hs

/-- The canonical powers are not unique as names in the all-term witness
class. Thus a theorem assuming literal uniqueness of designated witnesses
cannot be instantiated with this class just from the powers arithmetic. -/
theorem closed_name_not_unique {t : V} (ht : ClosedTerm t) :
    ∃ u, ClosedTerm u ∧ value u = value t ∧ u ≠ t := by
  refine ⟨Code.add t 0, ?_, by simp, ?_⟩
  · intro v r
    rw [Code.sub_add, ht v r, Code.sub_zero]
  · exact ne_of_gt ((le_pair_left _ _).trans_lt (tag_lt ⟪t,0⟫ 3 (by decide)))

/-- The condition from the last example in Paper II §5.3. -/
def PowerRegularity (T : V → Prop) : Prop := ∀ i : V, GoodAt T (Exp.exp i)

open PropSnd.Witness

private def powGuardFormula : Semisentence ℒₒᵣ 2 := “x b. ∃ i < b, !expDef.val x i”

noncomputable def powGuard (b : V) : V :=
  qf 1 ![variableTerm 0,num b] powGuardFormula

def powGuardP (b : Program) : Program :=
  qfP 1 ![.varTerm .zero,.num b] powGuardFormula

@[simp] theorem powGuardP_eval (b : Program) (x : V) :
    (powGuardP b).eval x = powGuard (b.eval x) := by
  rw [powGuardP, eval_qfP]
  unfold powGuard
  congr 1
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ => simp [Program.varTerm, variableTerm, Program.tag]

theorem powGuard_inst (b t : V) :
    replace 0 t (powGuard b) = qf 1 ![t,num b] powGuardFormula := by
  unfold powGuard
  rw [replace_qf_slot]
  · congr 1
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ => simp
  · intro m h
    have hh : (0 : ℕ) = 1 + m := Nat.cast_injective (R := V) (by simpa only [Nat.cast_zero] using h)
    omega

theorem powGuard_sent_inst (b : V) {t : V} (ht : ClosedTerm t) :
    Sent (replace 0 t (powGuard b)) := by
  rw [powGuard_inst]
  apply sent_qf
  intro i
  match i with
  | ⟨0,_⟩ => exact ht
  | ⟨1,_⟩ => exact num_closed _

theorem powGuard_truth {T : V → Prop} (cl : TermClauses T) (b : V)
    {t : V} (ht : ClosedTerm t) :
    T (replace 0 t (powGuard b)) ↔ ∃ i < b, value t = Exp.exp i := by
  rw [powGuard_inst, truth_qf_term cl]
  · have hh : (fun i : Fin 2 => value (![t,num b] i)) = ![value t,b] := by
      funext i; match i with
      | ⟨0,_⟩ | ⟨1,_⟩ => simp [val_num]
    simp [hh,powGuardFormula, (exp_defined_deltaZero (V := V)).iff]
  · intro i
    match i with
    | ⟨0,_⟩ => exact ht
    | ⟨1,_⟩ => exact num_closed _

theorem powGuard_onlyZero (b v r : V) (hv : v ≠ 0) :
    replace v r (powGuard b) = powGuard b := by
  have he : (fun i : Fin 2 => replaceTerm v r (![variableTerm 0,num b] i)) =
      ![variableTerm 0,num b] := by
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ => simp [Ne.symm hv]
  unfold powGuard
  rw [replace_qf _ _ _ _ _ (fun _ _ _ i => congrFun he i), he]

end PropSnd.Hilbert.Progression
