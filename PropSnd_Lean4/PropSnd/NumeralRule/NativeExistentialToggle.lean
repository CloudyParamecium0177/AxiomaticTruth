import PropSnd.Witness.Normalize
import PropSnd.Arithmetic.PrimitiveRecursive

/-! A local change of sign on arithmetic formula codes. A run of 2k leading
negations is exchanged with a run of 2k+1. The program counts only the
parity, by arithmetic course-of-values recursion. No truth induction. -/
namespace PropSnd.NumeralRule.NativeExistential
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open Code
open private lt_negF lt_andL lt_andR lt_allQF from PropSnd.Witness.Normalize
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def parityStep : Program :=
  .condEq (.modulo Program.k (.constant 4)) .one
    (.condEq (.entry Program.acc (.quot Program.k (.constant 4))) .one .zero .one)
    .zero

def parityP : Program := .byCode parityStep .arg .zero

def toggleP : Program :=
  .condEq parityP .one (.quot .arg (.constant 4)) (.neg .arg)

noncomputable def odd (p : V) : Prop := parityP.eval p = 1
noncomputable def toggle (p : V) : V := toggleP.eval p
instance toggleDef : Language.DefinableFunction₁ ℒₒᵣ (toggle (V := V)) := progDef _

theorem parity_eval (p : V) : odd p ↔
    p % 4 = 1 ∧ nth (Program.tab parityStep p 0) (p/4) ≠ 1 := by
  unfold odd parityP
  rw [Program.eval_below]
  simp only [Program.eval_arg,Program.eval_zero]
  generalize Program.tab parityStep p 0 = hist
  simp only [parityStep, Program.eval_condEq,Program.eval_modulo,Program.k,Program.eval_fst,
    Program.eval_arg,pi₁_pair,Program.eval_one,Program.eval_constant,Program.eval_zero,
    Program.eval_entry, Program.acc, Program.eval_snd,pi₂_pair,Program.eval_quot,Nat.cast_ofNat]
  split_ifs <;> simp_all

@[simp] theorem odd_eqn (s t : V) : ¬odd (eqn s t) := by simp [parity_eval,eqn]

@[simp] theorem odd_conj (p q : V) : ¬odd (Code.and p q) := by
  have m : (Code.and p q) % 4 = 2 := by simpa [Code.and] using tag_mod ⟪p,q⟫ 2 (by decide)
  have h : (2 : V) ≠ 1 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 1)
  simp [parity_eval,m,h]

@[simp] theorem odd_quant (v p : V) : ¬odd (allQ v p) := by
  have m : (allQ v p) % 4 = 3 := by simpa [allQ] using tag_mod ⟪v,p⟫ 3 (by decide)
  have h : (3 : V) ≠ 1 := by exact_mod_cast (by decide : (3 : ℕ) ≠ 1)
  simp [parity_eval,m,h]

theorem neg_div (p : V) : (Code.neg p) / 4 = p := by
  simpa [Code.neg] using tag_div p 1 (by decide)

@[simp] theorem odd_neg (p : V) : odd (Code.neg p) ↔ ¬odd p := by
  have m : (Code.neg p) % 4 = 1 := by simp [Code.neg]
  rw [parity_eval,m,neg_div,Program.tab_entry _ _ _ _ (lt_negF p)]
  simp only [odd,parityP,Program.eval_below,Program.eval_arg,Program.eval_zero,true_and]

theorem odd_replace (x r : V) : ∀ p : V, odd (replace x r p) ↔ odd p := by
  apply paStrong (P := fun p : V => odd (replace x r p) ↔ odd p)
  · unfold odd; arith_def
  intro f ih
  rcases formulaCases f with ⟨s,t,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨v,p,rfl⟩
  · simp
  · simp [ih p (lt_negF p)]
  · simp
  · rw [sub_allQ]
    split <;> simp

theorem toggle_of_even {p : V} (hp : ¬odd p) : toggle p = Code.neg p := by
  unfold odd at hp
  simp [toggle,toggleP,hp]

theorem toggle_neg_of_even {p : V} (hp : ¬odd p) : toggle (Code.neg p) = p := by
  have he : parityP.eval (Code.neg p) = 1 := (odd_neg p).mpr hp
  simp [toggle,toggleP,he,neg_div]

theorem odd_cases {p : V} (hp : odd p) : ∃ q : V, p = Code.neg q ∧ ¬odd q := by
  rcases formulaCases p with ⟨s,t,rfl⟩ | ⟨q,rfl⟩ | ⟨q,r,rfl⟩ | ⟨v,q,rfl⟩
  · exact (odd_eqn _ _ hp).elim
  · exact ⟨q,rfl,(odd_neg _).mp hp⟩
  · exact (odd_conj _ _ hp).elim
  · exact (odd_quant _ _ hp).elim

theorem neg_toggle_of_odd {p : V} (hp : odd p) : Code.neg (toggle p) = p := by
  obtain ⟨q,rfl,hq⟩ := odd_cases hp
  rw [toggle_neg_of_even hq]

theorem toggle_twice (p : V) : toggle (toggle p) = p := by
  by_cases hp : odd p
  · obtain ⟨q,rfl,hq⟩ := odd_cases hp
    rw [toggle_neg_of_even hq,toggle_of_even hq]
  · rw [toggle_of_even hp,toggle_neg_of_even hp]

theorem toggle_double_neg (p : V) :
    toggle (Code.neg (Code.neg p)) = Code.neg (Code.neg (toggle p)) := by
  by_cases hp : odd p
  · rw [toggle_neg_of_even (show ¬odd (Code.neg p) by simp [hp]),neg_toggle_of_odd hp]
  · rw [toggle_of_even (show ¬odd (Code.neg (Code.neg p)) by simp [hp]),toggle_of_even hp]

theorem toggle_replace (x r p : V) :
    toggle (replace x r p) = replace x r (toggle p) := by
  by_cases hp : odd p
  · obtain ⟨q,rfl,hq⟩ := odd_cases hp
    rw [Code.sub_neg,toggle_neg_of_even hq,toggle_neg_of_even (by rwa [odd_replace])]
  · rw [toggle_of_even hp,toggle_of_even (by rwa [odd_replace]),Code.sub_neg]

theorem toggle_sent {p : V} (hp : Sent p) : Sent (toggle p) := by
  intro x r
  rw [← toggle_replace,hp x r]

theorem toggle_truth {T : V → Prop} (hn : ∀ p, Sent p → (T (Code.neg p) ↔ ¬T p))
    {p : V} (hp : Sent p) : T (toggle p) ↔ ¬ T p := by
  by_cases h : odd p
  · have hh := hn _ (toggle_sent hp)
    rw [neg_toggle_of_odd h] at hh
    simpa using (not_congr hh).symm
  · rw [toggle_of_even h,hn p hp]

end PropSnd.NumeralRule.NativeExistential
