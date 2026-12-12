import PropSnd.NumeralRule.NativeExistentialToggle

/-! An involutive translation between two interpretations of the *same*
quantifier tag. Negation runs are paired, never deleted wholesale.
Substitution and all code identities are proved by arithmetic induction. -/
namespace PropSnd.NumeralRule.NativeExistential
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open Code
open private lt_negF lt_andL lt_andR lt_allQF from PropSnd.Witness.Normalize
open scoped Classical
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The only binder in the new presentation; unlike Code.exQ this is one tag. -/
noncomputable def existsCode (v p : V) : V := ⟪v,p⟫*4+3

theorem exists_replace (x r v p : V) :
    replace x r (existsCode v p) =
      if v=x then existsCode v p else existsCode v (replace x r p) := sub_allQ x r v p

section
open Program

def dualStep : Program :=
  let d := quot k (constant 4)
  let m := modulo k (constant 4)
  let sign := call toggleP (entry acc d)
  condEq m zero k <|
    condEq m one (condEq (call parityP d) one (Program.neg (Program.neg sign)) sign) <|
    condEq m (constant 2) (conj (entry acc (fst d)) (entry acc (snd d))) <|
    Program.neg (Program.allQ (fst d) (call toggleP (entry acc (snd d))))

def dualP : Program := byCode dualStep arg zero

end

noncomputable def dual (p : V) : V := dualP.eval p
instance dualDef : Language.DefinableFunction₁ ℒₒᵣ (dual (V := V)) := progDef _

theorem dual_primrec : Primrec (Native.run dualP) := Native.run_primrec _

theorem dual_total : ProvablyFunctional dualP.graph.val := provablyFunctional_program _

private theorem unfoldDual (p : V) :
    dual p = dualStep.eval ⟪p, ⟪Program.tab dualStep p 0, 0⟫⟫ := by
  simp [dual,dualP,Program.eval_below]

private theorem prevDual (p a : V) (h : a < p) :
    nth (Program.tab dualStep p 0) a = dual a := by
  rw [Program.tab_entry _ _ _ _ h,unfoldDual]

private theorem dualStep_eval (p hist : V) :
    dualStep.eval ⟪p,⟪hist,0⟫⟫ =
      if p % 4 = 0 then p
      else if p % 4 = 1 then
        if odd (p/4) then Code.neg (Code.neg (toggle (nth hist (p/4))))
        else toggle (nth hist (p/4))
      else if p % 4 = 2 then Code.and (nth hist (π₁ (p/4))) (nth hist (π₂ (p/4)))
      else Code.neg (allQ (π₁ (p/4)) (toggle (nth hist (π₂ (p/4))))) := by
  simp [dualStep,Program.k,Program.acc,odd,toggle]

theorem dual_eqn (s t : V) : dual (eqn s t) = eqn s t := by
  have m : (eqn s t) % 4 = 0 := by simp [eqn]
  rw [unfoldDual,dualStep_eval,if_pos m]

theorem dual_neg (p : V) : dual (Code.neg p) =
    if odd p then Code.neg (Code.neg (toggle (dual p))) else toggle (dual p) := by
  have m : (Code.neg p) % 4 = 1 := by simp [Code.neg]
  rw [unfoldDual,dualStep_eval,m,if_neg (by simp : (1 : V) ≠ 0),if_pos rfl,neg_div,prevDual _ _ (lt_negF p)]

theorem dual_conj (p q : V) : dual (Code.and p q) = Code.and (dual p) (dual q) := by
  have d : (Code.and p q) / 4 = ⟪p,q⟫ := by simpa [Code.and] using tag_div ⟪p,q⟫ 2 (by decide)
  have m : (Code.and p q) % 4 = 2 := by simpa [Code.and] using tag_mod ⟪p,q⟫ 2 (by decide)
  have h0 : (2 : V) ≠ 0 := by exact_mod_cast (by decide : (2:ℕ) ≠ 0)
  have h1 : (2 : V) ≠ 1 := by exact_mod_cast (by decide : (2:ℕ) ≠ 1)
  rw [unfoldDual,dualStep_eval,m,if_neg h0,if_neg h1,if_pos rfl,d,pi₁_pair,pi₂_pair,
    prevDual _ _ (lt_andL p q),prevDual _ _ (lt_andR p q)]

theorem dual_quant (v p : V) : dual (allQ v p) = Code.neg (allQ v (toggle (dual p))) := by
  have d : (allQ v p) / 4 = ⟪v,p⟫ := by simpa [allQ] using tag_div ⟪v,p⟫ 3 (by decide)
  have m : (allQ v p) % 4 = 3 := by simpa [allQ] using tag_mod ⟪v,p⟫ 3 (by decide)
  have h0 : (3 : V) ≠ 0 := by exact_mod_cast (by decide : (3:ℕ) ≠ 0)
  have h1 : (3 : V) ≠ 1 := by exact_mod_cast (by decide : (3:ℕ) ≠ 1)
  have h2 : (3 : V) ≠ 2 := by exact_mod_cast (by decide : (3:ℕ) ≠ 2)
  rw [unfoldDual,dualStep_eval,m,if_neg h0,if_neg h1,if_neg h2,d,pi₁_pair,pi₂_pair,
    prevDual _ _ (lt_allQF v p)]

theorem dual_double_neg (p : V) :
    dual (Code.neg (Code.neg p)) = Code.neg (Code.neg (dual p)) := by
  by_cases hp : odd p <;> simp [dual_neg,hp,toggle_double_neg,toggle_twice]

theorem dual_toggle (p : V) : dual (toggle p) = toggle (dual p) := by
  by_cases hp : odd p
  · obtain ⟨q,rfl,hq⟩ := odd_cases hp
    rw [toggle_neg_of_even hq,dual_neg,if_neg hq,toggle_twice]
  · rw [toggle_of_even hp,dual_neg,if_neg hp]

theorem dual_twice : ∀ p : V, dual (dual p) = p := by
  apply paStrong (P := fun p : V => dual (dual p) = p)
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨s,t,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨v,p,rfl⟩
  · rw [dual_eqn,dual_eqn]
  · rw [dual_neg]
    split
    · next h => rw [dual_double_neg,dual_toggle,ih p (lt_negF p),neg_toggle_of_odd h]
    · next h => rw [dual_toggle,ih p (lt_negF p),toggle_of_even h]
  · rw [dual_conj,dual_conj,ih p (lt_andL p q),ih q (lt_andR p q)]
  · rw [dual_quant,dual_neg,if_neg (odd_quant _ _),dual_quant,toggle_neg_of_even (odd_quant _ _),
      dual_toggle,toggle_twice,ih p (lt_allQF v p)]

theorem dual_replace (x r : V) : ∀ p : V, dual (replace x r p) = replace x r (dual p) := by
  apply paStrong (P := fun p : V => dual (replace x r p) = replace x r (dual p))
  · arith_def
  intro f ih
  rcases formulaCases f with ⟨s,t,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨v,p,rfl⟩
  · rw [sub_eqn,dual_eqn,dual_eqn,sub_eqn]
  · simp only [Code.sub_neg,dual_neg,odd_replace,ih p (lt_negF p),toggle_replace]
    split <;> simp
  · rw [sub_and,dual_conj,dual_conj,sub_and,ih p (lt_andL p q),ih q (lt_andR p q)]
  · rw [sub_allQ,dual_quant,Code.sub_neg,sub_allQ]
    split_ifs
    · rw [dual_quant]
    · rw [dual_quant,ih p (lt_allQF v p),toggle_replace]

theorem dual_simulUpTo (xs ts p : V) :
    ∀ n : V, dual (simulUpTo n xs ts p) = simulUpTo n xs ts (dual p) := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => rw [simulUpTo_succ,simulUpTo_succ,dual_replace,ih]

theorem dual_simul (xs ts p : V) :
    dual (simul xs ts p) = simul xs ts (dual p) := dual_simulUpTo xs ts p _

theorem dual_sent (p : V) : Sent (dual p) ↔ Sent p := by
  have forward (q : V) (hq : Sent q) : Sent (dual q) := by
    intro x r
    rw [←dual_replace,hq x r]
  exact ⟨fun h => by simpa only [dual_twice] using forward _ h,forward _⟩

end PropSnd.NumeralRule.NativeExistential
