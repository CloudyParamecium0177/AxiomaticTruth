import PropSnd.Witness.Assignment
import PropSnd.Witness.Functional

/-! Paper II, Appendix A. Erasure uses substitution of zero to decide whether the
bound variable occurs free. All inductions over codes are arithmetic inductions in
an arbitrary model of PA. -/
namespace PropSnd.Witness.EraseVacuous
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness Code
open private lt_negF lt_andL lt_andR lt_allQF from PropSnd.Witness.Normalize

section
open Program

def step : Program :=
  let d := quot k (constant 4)
  let m := modulo k (constant 4)
  let body := snd d
  let v := fst d
  let child := entry acc body
  condEq m zero k <| condEq m one (.neg (entry acc d)) <|
    condEq m (constant 2) (.conj (entry acc (fst d)) child) <|
    condEq (.replace v zero body) body child (.allQ v child)

def eraseProg : Program := byCode step arg zero
end

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable def erase (p : V) : V := eraseProg.eval p

instance eraseDef : Language.DefinableFunction₁ ℒₒᵣ (erase (V := V)) := progDef _

theorem eraseTotal : ProvablyFunctional eraseProg.graph.val := provablyFunctional_program _

private theorem unfoldErase (p : V) :
    erase p = step.eval ⟪p, ⟪Program.tab step p 0, 0⟫⟫ := by
  simp [erase, eraseProg, Program.eval_below]

private theorem prev (p q : V) (h : q < p) : nth (Program.tab step p 0) q = erase q := by
  rw [Program.tab_entry _ _ _ _ h, unfoldErase]

private theorem step_eval (f hist : V) : step.eval ⟪f, ⟪hist, 0⟫⟫ =
    if f % 4 = 0 then f
    else if f % 4 = 1 then Code.neg (nth hist (f / 4))
    else if f % 4 = 2 then Code.and (nth hist (π₁ (f / 4))) (nth hist (π₂ (f / 4)))
    else if replace (π₁ (f / 4)) 0 (π₂ (f / 4)) = π₂ (f / 4)
    then nth hist (π₂ (f / 4)) else allQ (π₁ (f / 4)) (nth hist (π₂ (f / 4))) := by
  simp [step, Program.k, Program.acc, Program.allQ, Program.tag, Code.allQ]

@[simp] theorem erase_eqn (u t : V) : erase (eqn u t) = eqn u t := by
  rw [unfoldErase, step_eval, if_pos (by simp [eqn])]

@[simp] theorem erase_neg (p : V) : erase (Code.neg p) = Code.neg (erase p) := by
  have d : (Code.neg p) / 4 = p := by simpa [Code.neg] using tag_div p 1 (by decide)
  have m : (Code.neg p) % 4 = 1 := by simp [Code.neg]
  rw [unfoldErase, step_eval, m, if_neg (by exact_mod_cast (by decide : (1:ℕ) ≠ 0)), if_pos rfl, d, prev _ _ (lt_negF p)]

@[simp] theorem erase_and (p q : V) : erase (Code.and p q) = Code.and (erase p) (erase q) := by
  have d : (Code.and p q) / 4 = ⟪p, q⟫ := by simpa [Code.and] using tag_div ⟪p,q⟫ 2 (by decide)
  have m : (Code.and p q) % 4 = 2 := by simpa [Code.and] using tag_mod ⟪p,q⟫ 2 (by decide)
  rw [unfoldErase, step_eval, m, if_neg (by exact_mod_cast (by decide : (2:ℕ) ≠ 0)),
    if_neg (by exact_mod_cast (by decide : (2:ℕ) ≠ 1)), if_pos rfl, d, pi₁_pair, pi₂_pair,
    prev _ _ (lt_andL p q), prev _ _ (lt_andR p q)]

open Classical in
theorem erase_allQ (v p : V) : erase (allQ v p) =
    if FreeIn v p then allQ v (erase p) else erase p := by
  have d : (allQ v p) / 4 = ⟪v,p⟫ := by simpa [allQ] using tag_div ⟪v,p⟫ 3 (by decide)
  have m : (allQ v p) % 4 = 3 := by simpa [allQ] using tag_mod ⟪v,p⟫ 3 (by decide)
  rw [unfoldErase, step_eval, m, if_neg (by exact_mod_cast (by decide : (3:ℕ) ≠ 0)),
    if_neg (by exact_mod_cast (by decide : (3:ℕ) ≠ 1)),
    if_neg (by exact_mod_cast (by decide : (3:ℕ) ≠ 2)), d, pi₁_pair, pi₂_pair,
    prev _ _ (lt_allQF v p)]
  by_cases h : FreeIn v p
  · rw [if_neg ((freeIn_iff_zero v p).mp h), if_pos h]
  · rw [if_pos (not_not.mp (mt (freeIn_iff_zero v p).mpr h)), if_neg h]

theorem freeIn_erase (x : V) : ∀ p : V, FreeIn x (erase p) ↔ FreeIn x p := by
  apply paStrong
  · simp only [freeIn_iff_zero]; arith_def
  intro p ih
  rcases formulaCases p with ⟨t,u,rfl⟩ | ⟨q,rfl⟩ | ⟨q,r,rfl⟩ | ⟨v,q,rfl⟩
  · simp
  · simp only [erase_neg, freeIn_neg_iff, ih q (lt_negF q)]
  · simp only [erase_and, freeIn_and_iff, ih q (lt_andL q r), ih r (lt_andR q r)]
  · rw [erase_allQ]
    by_cases h : FreeIn v q
    · simp only [h, if_true, freeIn_allQ_iff, ih q (lt_allQF v q)]
    · simp only [h, if_false, freeIn_allQ_iff, ih q (lt_allQF v q)]
      exact ⟨fun hx => ⟨fun e => h (e ▸ hx), hx⟩, And.right⟩

@[simp] theorem sent_erase (p : V) : Sent (erase p) ↔ Sent p := by
  simp only [sent_iff_not_freeIn, freeIn_erase]

private theorem replace_of_not_free {v p : V} (h : ¬ FreeIn v p) (t : V) : replace v t p = p :=
  not_not.mp (fun hn => h ⟨t, hn⟩)

theorem erase_replace (x : V) {t : V} (ht : ClosedTerm t) :
    ∀ p : V, erase (replace x t p) = replace x t (erase p) := by
  apply paStrong
  · arith_def
  intro p ih
  rcases formulaCases p with ⟨a,b,rfl⟩ | ⟨q,rfl⟩ | ⟨q,r,rfl⟩ | ⟨v,q,rfl⟩
  · simp
  · simp [ih q (lt_negF q)]
  · simp [ih q (lt_andL q r), ih r (lt_andR q r)]
  · by_cases hv : v = x
    · subst v
      rw [sub_allQ, if_pos rfl, erase_allQ]
      by_cases h : FreeIn x q
      · simp [h]
      · simp only [h, if_false]
        exact (replace_of_not_free (mt (freeIn_erase x q).mp h) t).symm
    · have keep := freeIn_replace_iff (Ne.symm hv) ht q
      rw [sub_allQ, if_neg hv, erase_allQ, erase_allQ]
      by_cases h : FreeIn v q
      · rw [if_pos (keep.mpr h), if_pos h, sub_allQ, if_neg hv, ih q (lt_allQF v q)]
      · rw [if_neg (mt keep.mp h), if_neg h, ih q (lt_allQF v q)]

theorem erase_simulUpTo (xs ts p : V) : ∀ n : V, ClosedUpTo n ts →
    erase (simulUpTo n xs ts p) = simulUpTo n xs ts (erase p) := by
  intro n
  induction n using paInd
  · unfold ClosedUpTo Code.ClosedTerm; arith_def
  case z => simp
  case step n ih =>
    intro h
    rw [simulUpTo_succ, simulUpTo_succ, erase_replace _ (h n (by simp)),
      ih fun i hi => h i (lt_trans hi (lt_add_one n))]

theorem erase_simul (xs ts p : V) (h : ClosedUpTo (len xs) ts) :
    erase (simul xs ts p) = simul xs ts (erase p) := erase_simulUpTo xs ts p _ h

end PropSnd.Witness.EraseVacuous
