import PropSnd.Arithmetic.Closed

namespace PropSnd.Arithmetic.Code
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Program
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Assign 0 to free variables. Only values of closed terms enter truth. -/
def valueStep : Program :=
  let d := quot (minus k one) (constant 4)
  let m := modulo (minus k one) (constant 4)
  let l := entry acc (fst d)
  let r := entry acc (snd d)
  condEq k zero zero (condEq m zero zero (condEq m one (plus (entry acc d) one)
    (condEq m (constant 2) (plus l r) (times l r))))

noncomputable def value (t : V) := (byCode valueStep arg zero).eval t

private theorem prevVal (n i : V) (h : i < n) : nth (tab valueStep n (0:V)) i = value i := by
  rw [tab_entry _ _ _ _ h]; simp [value,eval_below]

private theorem value_eq (n : V) :
    value n =
      let d := (n-1)/4
      let m := (n-1)%4
      let hist := tab valueStep n (0:V)
      if n=0 then 0 else if m=0 then 0 else if m=1 then nth hist d + 1
      else if m=2 then nth hist (π₁ d) + nth hist (π₂ d) else nth hist (π₁ d) * nth hist (π₂ d) := by
  unfold value
  rw [eval_below]
  simp [valueStep,k,acc]

@[simp] theorem val_zero : value (0:V) = 0 := by rw [value_eq]; simp

@[simp] theorem val_variableTerm (v : V) : value (variableTerm v) = 0 := by
  have pos : 0 < variableTerm v := by
    apply lt_of_le_of_lt (zero_le v)
    simpa [variableTerm] using tag_lt v 1 (by decide)
  have ep : variableTerm v - 1 = v*4+(0:V) := by simp [variableTerm]
  have em : (variableTerm v - 1)%4 = (0:V) := by rw [ep]; simp
  rw [value_eq]
  simp [em, ne_of_gt pos]

@[simp] theorem val_succ (t : V) : value (succ t) = value t + 1 := by
  have pos : 0 < succ t := by
    apply lt_of_le_of_lt (zero_le t)
    simpa [succ] using tag_lt t 2 (by decide)
  have lt := tag_lt t 2 (by decide)
  have hl : t < succ t := lt
  have ep : succ t - 1 = t*4+(1:V) := by simpa using pred_tag t 1
  have ed : (succ t - 1)/4 = t := by rw [ep]; simpa using tag_div t 1 (by decide)
  have em : (succ t - 1)%4 = (1:V) := by rw [ep]; simp
  have hn0 : (1:V) ≠ 0 := by exact_mod_cast (by decide : (1:Nat) ≠ 0)
  rw [value_eq]
  simp [ed, em, ne_of_gt pos, hn0, prevVal _ _ hl]

@[simp] theorem val_add (t u : V) : value (add t u) = value t + value u := by
  have pos : 0 < add t u := by
    apply lt_of_le_of_lt (zero_le ⟪t,u⟫)
    simpa [add] using tag_lt ⟪t,u⟫ 3 (by decide)
  have lt := tag_lt ⟪t,u⟫ 3 (by decide)
  have hl : t < add t u := (le_pair_left _ _).trans_lt lt
  have hr : u < add t u := (le_pair_right _ _).trans_lt lt
  have ep : add t u - 1 = ⟪t,u⟫*4+(2:V) := by simpa using pred_tag ⟪t,u⟫ 2
  have ed : (add t u - 1)/4 = ⟪t,u⟫ := by rw [ep]; simpa using tag_div ⟪t,u⟫ 2 (by decide)
  have em : (add t u - 1)%4 = (2:V) := by rw [ep]; simpa using tag_mod ⟪t,u⟫ 2 (by decide)
  have hn0 : (2:V) ≠ 0 := by exact_mod_cast (by decide : (2:Nat) ≠ 0)
  have hn1 : (2:V) ≠ 1 := by exact_mod_cast (by decide : (2:Nat) ≠ 1)
  rw [value_eq]
  simp [ed, em, ne_of_gt pos, hn0, hn1, prevVal _ _ hl, prevVal _ _ hr]

@[simp] theorem val_mul (t u : V) : value (mul t u) = value t * value u := by
  have pos : 0 < mul t u := by
    apply lt_of_le_of_lt (zero_le ⟪t,u⟫)
    simpa [mul] using tag_lt ⟪t,u⟫ 4 (by decide)
  have lt := tag_lt ⟪t,u⟫ 4 (by decide)
  have hl : t < mul t u := (le_pair_left _ _).trans_lt lt
  have hr : u < mul t u := (le_pair_right _ _).trans_lt lt
  have ep : mul t u - 1 = ⟪t,u⟫*4+(3:V) := by simpa using pred_tag ⟪t,u⟫ 3
  have ed : (mul t u - 1)/4 = ⟪t,u⟫ := by rw [ep]; simpa using tag_div ⟪t,u⟫ 3 (by decide)
  have em : (mul t u - 1)%4 = (3:V) := by rw [ep]; simpa using tag_mod ⟪t,u⟫ 3 (by decide)
  have hn0 : (3:V) ≠ 0 := by exact_mod_cast (by decide : (3:Nat) ≠ 0)
  have hn1 : (3:V) ≠ 1 := by exact_mod_cast (by decide : (3:Nat) ≠ 1)
  rw [value_eq]
  simp [ed, em, ne_of_gt pos, hn0, hn1, prevVal _ _ hl, prevVal _ _ hr]

instance : Language.DefinableFunction₁ ℒₒᵣ (value (V := V)) := progDef _

@[simp] theorem val_num (a : V) : value (Code.num a) = a := by
  induction a using paInd
  · arith_def
  case z => simp [Code.num]
  case step n ih => change value (Code.shift (n+1) 0) = n+1; rw [shift_succ, val_succ]; exact congrArg (·+1) ih

def ClosedTerm (t : V) := ∀ x r, replaceTerm x r t = t
theorem num_closed (a : V) : ClosedTerm (Code.num a) := fun _ _ => sub_num _ _ _

end PropSnd.Arithmetic.Code
