import PropSnd.NumeralRule.ParityNative

namespace PropSnd.NumeralRule.Parity
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem form (p : V) : IsFormula ℒₒᵣ (encodeFormula p) := (encode_signed p).1
private theorem cmp (p : V) : IsFormula ℒₒᵣ (encodeComplement p) := (encode_signed p).2.1
private theorem neg_eq_cmp (p : V) : neg ℒₒᵣ (encodeFormula p) = encodeComplement p :=
  (encode_signed p).2.2.symm

private theorem enc_and (p q : V) :
    encodeFormula (Code.and p q) = qqAnd (encodeFormula p) (encodeFormula q) := by
  simp [encodeFormula,formulaPair_and]

private theorem enc_or (p q : V) :
    encodeFormula (Code.or p q) = qqOr (encodeFormula p) (encodeFormula q) := by
  change encodeFormula (Code.neg (Code.and (Code.neg p) (Code.neg q))) = _
  simp [encodeFormula,encodeComplement,formulaPair_neg,formulaPair_and]

private theorem em_pair (p : V) :
    (𝗣𝗔 : ArithmeticTheory).Derivable (insert (encodeFormula p) (insert (encodeComplement p) (∅:V))) :=
  Theory.Derivable.em (by simp [form,cmp]) (encodeFormula p) (by simp) (by simp [neg_eq_cmp])

private theorem or_left {s a b : V} (hb : IsFormula ℒₒᵣ b)
    (h : (𝗣𝗔 : ArithmeticTheory).Derivable (insert a s)) :
    (𝗣𝗔 : ArithmeticTheory).Derivable (insert (qqOr a b) s) := by
  apply Theory.Derivable.or
  exact Theory.Derivable.wk (by simp [h.isFormulaSet.insert.1,h.isFormulaSet.insert.2,hb])
    (by intro x hx; simp at hx ⊢; tauto) h

private theorem or_right {s a b : V} (ha : IsFormula ℒₒᵣ a)
    (h : (𝗣𝗔 : ArithmeticTheory).Derivable (insert b s)) :
    (𝗣𝗔 : ArithmeticTheory).Derivable (insert (qqOr a b) s) := by
  apply Theory.Derivable.or
  exact Theory.Derivable.wk (by simp [h.isFormulaSet.insert.1,h.isFormulaSet.insert.2,ha])
    (by intro x hx; simp at hx ⊢; tauto) h

private theorem cmp_and (p q : V) :
    encodeComplement (Code.and p q) = qqOr (encodeComplement p) (encodeComplement q) := by
  simp [encodeComplement,formulaPair_and]

private theorem cmp_or (p q : V) :
    encodeComplement (Code.or p q) = qqAnd (encodeComplement p) (encodeComplement q) := by
  change encodeComplement (Code.neg (Code.and (Code.neg p) (Code.neg q))) = _
  simp [encodeFormula,encodeComplement,formulaPair_neg,formulaPair_and]

private theorem cmp_neg (p : V) :
    encodeComplement (Code.neg p) = encodeFormula p := by
  simp [encodeComplement,formulaPair_neg]

private theorem native_pre_sequent (base : Semisentence ℒₒᵣ 2) (K i n : V) :
    i<n → (𝗣𝗔 : ArithmeticTheory).Derivable
      (insert (encodeComplement (pre base K n)) (insert (encodeComplement (q base K i)) (∅:V))) := by
  induction n using paInd
  · unfold encodeComplement pre
    arith_def
  case z => simp
  case step n ih =>
    intro hn
    rw [pre_step,cmp_and,cmp_neg]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hn) with h | rfl
    · exact or_left (form (q base K n)) (ih h)
    · exact or_right (cmp (pre base K i)) (em_pair (q base K i))

private theorem native_hit_pair_lt (base : Semisentence ℒₒᵣ 2) (K i j : V) (h : i<j) :
    (𝗣𝗔 : ArithmeticTheory).Derivable
      (insert (encodeComplement (hit base K j)) (insert (encodeComplement (hit base K i)) (∅:V))) := by
  have h₁ := (native_pre_sequent base K i j h).exchange
  have h₂ := or_left (cmp (pre base K i)) h₁
  have h₃ := or_right (cmp (q base K j)) h₂.exchange
  simpa only [hit_exact,cmp_and] using h₃

private theorem native_hit_pair (base : Semisentence ℒₒᵣ 2) (K i j : V) (h : i≠j) :
    (𝗣𝗔 : ArithmeticTheory).Derivable
      (insert (encodeComplement (hit base K j)) (insert (encodeComplement (hit base K i)) (∅:V))) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact native_hit_pair_lt base K i j hlt
  · exact (h rfl).elim
  · exact (native_hit_pair_lt base K j i hgt).exchange

private theorem native_fold_against (base : Semisentence ℒₒᵣ 2) (K b s : V)
    (hself : b%2=b) (hH : ∀ j, j%2=b → (𝗣𝗔 : ArithmeticTheory).Derivable
      (insert (encodeComplement (hit base K j)) s)) (n : V) :
    b<n → (𝗣𝗔 : ArithmeticTheory).Derivable
      (insert (encodeComplement (parityFold base K b n)) s) := by
  induction n using paInd
  · unfold encodeComplement parityFold
    arith_def
  case z => simp
  case step n ih =>
    intro hb
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hb) with h | rfl
    · rw [parityFold_step]
      by_cases hm : n%2=b
      · rw [if_pos hm,if_neg (ne_of_gt h),cmp_or]
        exact Theory.Derivable.and (ih h) (hH n hm)
      · rw [if_neg hm]; exact ih h
    · rw [parityFold_step,if_pos hself,if_pos rfl]
      exact hH b hself

private theorem native_fold_pair (base : Semisentence ℒₒᵣ 2) (K p : V) (hp : 0<p) :
    (𝗣𝗔 : ArithmeticTheory).Derivable
     (insert (encodeComplement (parityFold base K 0 (p+1)))
       (insert (encodeComplement (parityFold base K 1 (p+1))) (∅:V))) := by
  have h0 : (0:V)%2=0 := by simp
  have h1 : (1:V)%2=1 := mod_eq_self_of_lt (by exact_mod_cast (by decide : (1:ℕ)<2))
  have hP : (1:V)<p+1 := by simpa only [zero_add] using add_lt_add_right hp 1
  apply native_fold_against base K 0 _ h0 _ (p+1) ((zero_le _).trans_lt (lt_add_one p))
  intro j hj
  apply Theory.Derivable.exchange
  apply native_fold_against base K 1 _ h1 _ (p+1) hP
  intro i hi
  exact native_hit_pair base K j i (fun h => by subst i; exact zero_ne_one (hj.symm.trans hi))

private theorem native_incompat_pos (base : Semisentence ℒₒᵣ 2) (K p : V) (hp : 0<p) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (encodeFormula (Code.neg (Code.and (sigma base K 0 p) (sigma base K 1 p)))) := by
  have raw := native_fold_pair base K p hp
  let t := Code.eqn (Code.num p) (Code.num p)
  have d := or_left (cmp t) raw
  have e := or_left (cmp t) d.exchange
  have e' := Theory.Derivable.or e.exchange
  have eq (b : V) : encodeComplement (sigma base K b p) =
      qqOr (encodeComplement (parityFold base K b (p+1))) (encodeComplement t) := by
    rw [sigma_exact,cmp_and]
  rw [show encodeFormula (Code.neg (Code.and (sigma base K 0 p) (sigma base K 1 p))) =
    encodeComplement (Code.and (sigma base K 0 p) (sigma base K 1 p)) from by
      simp [encodeFormula,encodeComplement,formulaPair_neg],cmp_and]
  rw [eq,eq]
  exact Theory.Derivable.toProvable e'

theorem native_sigma_incompatible (base : Semisentence ℒₒᵣ 2) (K p : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (encodeFormula (Code.neg (Code.and (sigma base K 0 p) (sigma base K 1 p)))) := by
  by_cases hp : 0<p
  · exact native_incompat_pos base K p hp
  have hp0 : p=0 := le_antisymm (not_lt.mp hp) (zero_le _)
  subst p
  let t : V := Code.eqn 0 0
  have hm : (0:V)%2 ≠ 1 := by simp
  have hs : encodeComplement (sigma base K 1 (0:V)) =
      qqOr (encodeFormula t) (encodeComplement t) := by
    rw [sigma_exact,cmp_and,parityFold_step,if_neg hm,parityFold_zero,cmp_neg]
    simp [Code.num,t]
  have hd : (𝗣𝗔 : ArithmeticTheory).Derivable (insert (encodeComplement (sigma base K 1 (0:V))) (∅:V)) := by
    rw [hs]
    exact Theory.Derivable.or (em_pair t)
  have d₀ : (𝗣𝗔 : ArithmeticTheory).Derivable
      (insert (encodeComplement (sigma base K 0 0)) (insert (encodeComplement (sigma base K 1 (0:V))) ∅)) :=
    Theory.Derivable.wk (by simp [cmp]) (by intro x hx; simp at hx ⊢; tauto) hd
  rw [show encodeFormula (Code.neg (Code.and (sigma base K 0 0) (sigma base K 1 0))) =
    encodeComplement (Code.and (sigma base K 0 0) (sigma base K 1 0)) from by
      simp [encodeFormula,encodeComplement,formulaPair_neg],cmp_and]
  exact Theory.Derivable.toProvable (Theory.Derivable.or d₀)

end
end PropSnd.NumeralRule.Parity
