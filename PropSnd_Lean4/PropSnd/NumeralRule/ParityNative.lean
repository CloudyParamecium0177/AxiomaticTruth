import Foundation.FirstOrder.Bootstrapping.DerivabilityCondition.EquationalTheory
import PropSnd.NumeralRule.Parity
import PropSnd.NumeralRule.NamedNativeTerminal
import PropSnd.NumeralRule.FinitePAProofEmpty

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

theorem native_fold_sequent (base : Semisentence ℒₒᵣ 2) (K b j n : V) (he : j%2=b) :
    j<n → (𝗣𝗔 : ArithmeticTheory).Derivable
      (insert (encodeFormula (parityFold base K b n)) (insert (encodeComplement (hit base K j)) (∅:V))) := by
  induction n using paInd
  · unfold parityFold encodeFormula
    arith_def
  case z => simp
  case step n ih =>
    intro hn
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hn) with h | rfl
    · have hb : b≤j := he ▸ mod_le j 2
      rw [parityFold_step]
      split
      · rw [if_neg (ne_of_gt (hb.trans_lt h)),enc_or]
        exact or_left (form (hit base K n)) (ih h)
      · exact ih h
    · rw [parityFold_step, if_pos he]
      split
      · exact em_pair (hit base K j)
      · rw [enc_or]
        exact or_right (form (parityFold base K b j)) (em_pair (hit base K j))

theorem native_hit_to_fold (base : Semisentence ℒₒᵣ 2) (K b j p : V)
    (he : j%2=b) (hj : j≤p) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (encodeFormula (Code.imp (hit base K j) (parityFold base K b (p+1)))) := by
  rw [encode_imp]
  apply Theory.Derivable.toProvable
  apply Theory.Derivable.or
  exact (native_fold_sequent base K b j (p+1) he (lt_succ_iff_le.mpr hj)).exchange

theorem native_hit_to_sigma_tag (base : Semisentence ℒₒᵣ 2) (K b j p : V)
    (he : j%2=b) (hj : j≤p) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (encodeFormula (Code.imp (hit base K j)
        (Code.imp (Code.eqn (Code.num p) (Code.num p)) (sigma base K b p)))) := by
  let h := hit base K j
  let f := parityFold base K b (p+1)
  let t := Code.eqn (Code.num p) (Code.num p)
  let z : V := insert (encodeComplement t) (insert (encodeComplement h) ∅)
  have hz : IsFormulaSet ℒₒᵣ z := by simp [z,cmp]
  have hf : (𝗣𝗔 : ArithmeticTheory).Derivable (insert (encodeFormula f) z) :=
    Theory.Derivable.wk (by simp [hz,form]) (by intro x hx; simp [z] at hx ⊢; tauto)
      (native_fold_sequent base K b j (p+1) he (lt_succ_iff_le.mpr hj))
  have ht : (𝗣𝗔 : ArithmeticTheory).Derivable (insert (encodeFormula t) z) :=
    Theory.Derivable.wk (by simp [hz,form]) (by intro x hx; simp [z] at hx ⊢; tauto) (em_pair t)
  have hft := Theory.Derivable.and hf ht
  have heq : encodeFormula (sigma base K b p) = qqAnd (encodeFormula f) (encodeFormula t) := by
    rw [sigma_exact,enc_and]
  rw [←heq] at hft
  have hh := Theory.Derivable.or (Theory.Derivable.exchange hft)
  have heh := Theory.Derivable.or (Theory.Derivable.exchange hh)
  simp only [encode_imp]
  exact Theory.Derivable.toProvable heh

theorem native_tag (p : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Code.eqn (Code.num p) (Code.num p))) := by
  let t : Bootstrapping.Term V ℒₒᵣ := ⟨encodeTerm (Code.num p), encodeTerm_arity 0 (Code.num p)⟩
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  have h := Bootstrapping.Arithmetic.eq_refl (𝗣𝗔 : ArithmeticTheory) t
  have hp := (Bootstrapping.tprovable_iff_provable (L := ℒₒᵣ) (T := 𝗣𝗔) (σ := (t ≐ t))).mp h
  simpa [t,encodeFormula,formulaPair_eqn] using hp

theorem native_hit_to_sigma (base : Semisentence ℒₒᵣ 2) (K b j p : V)
    (he : j%2=b) (hj : j≤p) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (encodeFormula (Code.imp (hit base K j) (sigma base K b p))) := by
  let h := hit base K j
  let f := parityFold base K b (p+1)
  let t := Code.eqn (Code.num p) (Code.num p)
  let z : V := insert (encodeComplement h) ∅
  have hz : IsFormulaSet ℒₒᵣ z := by simp [z,cmp]
  have hf : (𝗣𝗔 : ArithmeticTheory).Derivable (insert (encodeFormula f) z) :=
    native_fold_sequent base K b j (p+1) he (lt_succ_iff_le.mpr hj)
  have ht : (𝗣𝗔 : ArithmeticTheory).Derivable (insert (encodeFormula t) z) :=
    Theory.Derivable.wk (by simp [hz,form]) (by intro x hx; simp [z] at hx ⊢; tauto)
      (native_tag p).toDerivable
  have hft := Theory.Derivable.and hf ht
  have heq : encodeFormula (sigma base K b p) = qqAnd (encodeFormula f) (encodeFormula t) := by
    rw [sigma_exact,enc_and]
  rw [←heq] at hft
  rw [encode_imp]
  exact Theory.Derivable.toProvable (Theory.Derivable.or hft.exchange)

end
end PropSnd.NumeralRule.Parity
