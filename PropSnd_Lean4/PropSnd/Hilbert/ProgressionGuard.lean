import PropSnd.Hilbert.ProgressionRows
import PropSnd.Witness.Generator

namespace PropSnd.Hilbert.Progression
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Witness
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def guardFormula : Semisentence ℒₒᵣ 4 := “x h k b. ∃ i < b, x = h + k * i”

noncomputable def progressGuard (h k b : V) : V :=
  qf 1 ![variableTerm 0,num h,num k,num b] guardFormula

def progressGuardP (h k b : Program) : Program :=
  qfP 1 ![.varTerm .zero,.num h,.num k,.num b] guardFormula

@[simp] theorem progressGuardP_eval (h k b : Program) (x : V) :
    (progressGuardP h k b).eval x = progressGuard (h.eval x) (k.eval x) (b.eval x) := by
  rw [progressGuardP, eval_qfP]
  unfold progressGuard
  congr 1
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [Program.varTerm, variableTerm, Program.tag]

theorem progressGuard_inst (h k b t : V) :
    replace 0 t (progressGuard h k b) = qf 1 ![t,num h,num k,num b] guardFormula := by
  unfold progressGuard
  rw [replace_qf_slot]
  · congr 1
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp
  · intro m h
    have hh : (0 : ℕ) = 1 + m := Nat.cast_injective (R := V) (by simpa only [Nat.cast_zero] using h)
    omega

theorem progressGuard_sent_inst (h k b : V) {t : V} (ht : ClosedTerm t) :
    Sent (replace 0 t (progressGuard h k b)) := by
  rw [progressGuard_inst]
  apply sent_qf
  intro i
  match i with
  | ⟨0,_⟩ => exact ht
  | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => exact num_closed _

theorem progressGuard_truth {T : V → Prop} (cl : TermClauses T) (h k b : V)
    {t : V} (ht : ClosedTerm t) :
    T (replace 0 t (progressGuard h k b)) ↔ ∃ i < b, value t = h+k*i := by
  rw [progressGuard_inst, truth_qf_term cl]
  · have hh : (fun i : Fin 4 => value (![t,num h,num k,num b] i)) =
        ![value t,h,k,b] := by
      funext i; match i with
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [val_num]
    simp [hh,guardFormula]
  · intro i
    match i with
    | ⟨0,_⟩ => exact ht
    | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => exact num_closed _

theorem progressGuard_onlyZero (h k b v r : V) (hv : v ≠ 0) :
    replace v r (progressGuard h k b) = progressGuard h k b := by
  have he : (fun i : Fin 4 => replaceTerm v r (![variableTerm 0,num h,num k,num b] i)) =
      ![variableTerm 0,num h,num k,num b] := by
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [Ne.symm hv]
  unfold progressGuard
  rw [replace_qf _ _ _ _ _ (fun _ _ _ i => congrFun he i), he]

end PropSnd.Hilbert.Progression
