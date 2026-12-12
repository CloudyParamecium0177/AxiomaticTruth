import PropSnd.Arithmetic.Code

namespace PropSnd.Arithmetic.Code
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem prevT (x r n i : V) (h : i < n) :
    nth (Program.tab Program.replaceTermStep n ⟪x,r⟫) i = replaceTerm x r i := by
  rw [Program.tab_entry _ _ _ _ h]
  simp [replaceTerm, Program.replaceTerm, Program.eval_below]

private theorem prevF (x r n i : V) (h : i < n) :
    nth (Program.tab Program.replaceStep n ⟪x,r⟫) i = replace x r i := by
  rw [Program.tab_entry _ _ _ _ h]
  simp [replace, Program.replace, Program.eval_below]

private theorem replaceT_unfold (x r n : V) :
    replaceTerm x r n = Program.replaceTermStep.eval
      ⟪n,⟪Program.tab Program.replaceTermStep n ⟪x,r⟫,⟪x,r⟫⟫⟫ := by
  simp [replaceTerm, Program.replaceTerm, Program.eval_below]

private theorem replaceF_unfold (x r n : V) :
    replace x r n = Program.replaceStep.eval
      ⟪n,⟪Program.tab Program.replaceStep n ⟪x,r⟫,⟪x,r⟫⟫⟫ := by
  simp [replace, Program.replace, Program.eval_below]

@[simp] theorem interp_replaceT (x r t : Program) (v : V) :
    (Program.replaceTerm x r t).eval v = replaceTerm (x.eval v) (r.eval v) (t.eval v) := by
  simp [replaceTerm, Program.replaceTerm, Program.eval_below]

@[simp] theorem interp_replace (x r t : Program) (v : V) :
    (Program.replace x r t).eval v = replace (x.eval v) (r.eval v) (t.eval v) := by
  simp [replace, Program.replace, Program.eval_below]

theorem tag_lt (x : V) (n : Nat) (h : 0 < n) : x < x*4+(n : V) :=
  lt_of_le_of_lt (le_mul_of_one_le_right (zero_le _) (by exact_mod_cast (by decide : 1 ≤ 4)))
    (lt_add_of_pos_right _ (by exact_mod_cast h))

theorem pred_tag (x : V) (n : Nat) :
    x * 4 + ((n+1 : Nat) : V) - 1 = x * 4 + (n : V) := by
  rw [Nat.cast_succ, ←add_assoc, add_tsub_cancel_right]

theorem tag_div (x : V) (n : Nat) (h : n < 4) :
    (x*4+(n:V))/4 = x := div_mul_add _ _ (by exact_mod_cast h)
theorem tag_mod (x : V) (n : Nat) (h : n < 4) :
    (x*4+(n:V))%4 = n := mod_mul_add_of_lt _ _ (by exact_mod_cast h)

private theorem evalT (n h x r : V) :
    Program.replaceTermStep.eval ⟪n,⟪h,⟪x,r⟫⟫⟫ =
      let d := (n-1)/4
      let m := (n-1)%4
      if n = 0 then 0 else if m = 0 then (if d = x then r else n)
      else if m = 1 then succ (nth h d)
      else if m = 2 then add (nth h (π₁ d)) (nth h (π₂ d))
      else mul (nth h (π₁ d)) (nth h (π₂ d)) := by
  simp [Program.replaceTermStep, Program.k, Program.par, Program.acc,
    Program.succTerm, Program.addTerm, Program.mulTerm, Program.tag, succ, add, mul]

private theorem evalF (n h x r : V) :
    Program.replaceStep.eval ⟪n,⟪h,⟪x,r⟫⟫⟫ =
      let d := n/4
      let m := n%4
      if m = 0 then eqn (replaceTerm x r (π₁ d)) (replaceTerm x r (π₂ d))
      else if m = 1 then neg (nth h d)
      else if m = 2 then and (nth h (π₁ d)) (nth h (π₂ d))
      else if π₁ d = x then n else allQ (π₁ d) (nth h (π₂ d)) := by
  simp [Program.replaceStep, Program.k, Program.par, Program.acc,
    Program.eqn, Program.neg, Program.conj, Program.allQ, Program.tag, neg, and, allQ, eqn]

@[simp] theorem sub_zero (x r : V) : replaceTerm x r 0 = 0 := by
  rw [replaceT_unfold, evalT]; simp

@[simp] theorem sub_variableTerm (x r v : V) :
    replaceTerm x r (variableTerm v) = (if v=x then r else variableTerm v) := by
  have pos : 0 < variableTerm v := by
    apply lt_of_le_of_lt (zero_le v)
    simpa [variableTerm] using tag_lt v 1 (by decide)
  have ep : variableTerm v - 1 = v*4+(0:V) := by simp [variableTerm]
  have ed : (variableTerm v - 1)/4 = v := by rw [ep]; simp
  have em : (variableTerm v - 1)%4 = (0:V) := by rw [ep]; simp
  rw [replaceT_unfold, evalT]
  simp [ed, em, ne_of_gt pos]

@[simp] theorem sub_succ (x r t : V) :
    replaceTerm x r (succ t) = (succ (replaceTerm x r t)) := by
  have pos : 0 < succ t := by
    apply lt_of_le_of_lt (zero_le t)
    simpa [succ] using tag_lt t 2 (by decide)
  have lt := tag_lt t 2 (by decide)
  have hl : t < succ t := lt
  have ep : succ t - 1 = t*4+(1:V) := by simpa using pred_tag t 1
  have ed : (succ t - 1)/4 = t := by rw [ep]; simpa using tag_div t 1 (by decide)
  have em : (succ t - 1)%4 = (1:V) := by rw [ep]; simp
  have hn0 : (1:V) ≠ 0 := by exact_mod_cast (by decide : (1:Nat) ≠ 0)
  rw [replaceT_unfold, evalT]
  simp [ed, em, ne_of_gt pos, hn0, prevT x r _ _ hl]

@[simp] theorem sub_add (x r t u : V) :
    replaceTerm x r (add t u) = (add (replaceTerm x r t) (replaceTerm x r u)) := by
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
  rw [replaceT_unfold, evalT]
  simp [ed, em, ne_of_gt pos, hn0, hn1, prevT x r _ _ hl, prevT x r _ _ hr]

@[simp] theorem sub_mul (x r t u : V) :
    replaceTerm x r (mul t u) = (mul (replaceTerm x r t) (replaceTerm x r u)) := by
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
  rw [replaceT_unfold, evalT]
  simp [ed, em, ne_of_gt pos, hn0, hn1, prevT x r _ _ hl, prevT x r _ _ hr]

@[simp] theorem sub_eqn (x r t u : V) :
    replace x r (eqn t u) = (eqn (replaceTerm x r t) (replaceTerm x r u)) := by
  have ep : eqn t u = ⟪t,u⟫*4+(0:V) := by simp [eqn]
  have ed : (eqn t u)/4 = ⟪t,u⟫ := by rw [ep]; simp
  have em : (eqn t u)%4 = (0:V) := by rw [ep]; simp
  rw [replaceF_unfold, evalF]
  simp [ed, em]

@[simp] theorem sub_neg (x r p : V) :
    replace x r (neg p) = (neg (replace x r p)) := by
  have lt := tag_lt p 1 (by decide)
  have hl : p < neg p := by simpa [neg] using lt
  have ep : neg p = p*4+(1:V) := rfl
  have ed : (neg p)/4 = p := by rw [ep]; simpa using tag_div p 1 (by decide)
  have em : (neg p)%4 = (1:V) := by rw [ep]; simp
  have hn0 : (1:V) ≠ 0 := by exact_mod_cast (by decide : (1:Nat) ≠ 0)
  rw [replaceF_unfold, evalF]
  simp [ed, em, hn0, prevF x r _ _ hl]

@[simp] theorem sub_and (x r p q : V) :
    replace x r (and p q) = (and (replace x r p) (replace x r q)) := by
  have lt := tag_lt ⟪p,q⟫ 2 (by decide)
  have hl : p < and p q := (le_pair_left _ _).trans_lt lt
  have hr : q < and p q := (le_pair_right _ _).trans_lt lt
  have ep : and p q = ⟪p,q⟫*4+(2:V) := rfl
  have ed : (and p q)/4 = ⟪p,q⟫ := by rw [ep]; simpa using tag_div ⟪p,q⟫ 2 (by decide)
  have em : (and p q)%4 = (2:V) := by rw [ep]; simpa using tag_mod ⟪p,q⟫ 2 (by decide)
  have hn0 : (2:V) ≠ 0 := by exact_mod_cast (by decide : (2:Nat) ≠ 0)
  have hn1 : (2:V) ≠ 1 := by exact_mod_cast (by decide : (2:Nat) ≠ 1)
  rw [replaceF_unfold, evalF]
  simp [ed, em, hn0, hn1, prevF x r _ _ hl, prevF x r _ _ hr]

@[simp] theorem sub_allQ (x r v p : V) :
    replace x r (allQ v p) = (if v=x then allQ v p else allQ v (replace x r p)) := by
  have lt := tag_lt ⟪v,p⟫ 3 (by decide)
  have hr : p < allQ v p := (le_pair_right _ _).trans_lt lt
  have ep : allQ v p = ⟪v,p⟫*4+(3:V) := rfl
  have ed : (allQ v p)/4 = ⟪v,p⟫ := by rw [ep]; simpa using tag_div ⟪v,p⟫ 3 (by decide)
  have em : (allQ v p)%4 = (3:V) := by rw [ep]; simpa using tag_mod ⟪v,p⟫ 3 (by decide)
  have hn0 : (3:V) ≠ 0 := by exact_mod_cast (by decide : (3:Nat) ≠ 0)
  have hn1 : (3:V) ≠ 1 := by exact_mod_cast (by decide : (3:Nat) ≠ 1)
  rw [replaceF_unfold, evalF]
  simp [ed, em, hn0, hn1, prevF x r _ _ hr]

end PropSnd.Arithmetic.Code
