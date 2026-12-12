import PropSnd.NumeralRule.NamedEncodeNumerals
import PropSnd.NumeralRule.FinitePAProof
import Foundation.FirstOrder.Bootstrapping.DerivabilityCondition.PeanoMinus

namespace PropSnd.NumeralRule.NativeCheckedRejection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Definability
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def succTerm (n : V) : Bootstrapping.Term V ℒₒᵣ := ⟨successorNumeral n, successorNumeral_closed n⟩

theorem native_numeral_eq (n : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable (qqEQ (successorNumeral n) (numeral n)) := by
  letI : 𝚺₁-Function₁ (successorNumeral : V → V) := succNum_defined.to_definable
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  induction n using paInd
  · arith_def
  case z =>
    have h := Bootstrapping.Arithmetic.eq_refl (𝗣𝗔 : ArithmeticTheory) (𝕹 (0:V))
    have hp := (Bootstrapping.tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔)
      (σ := (𝕹 (0:V) ≐ 𝕹 (0:V)))).mp h
    simpa [successorNumeral_zero] using hp
  case step n ih =>
    have he : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ succTerm n ≐ 𝕹 n :=
      (Bootstrapping.tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔)
        (σ := (succTerm n ≐ 𝕹 n))).mpr ih
    have h₁ : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ succTerm n + 𝕹 (1:V) ≐ 𝕹 n + 𝕹 (1:V) :=
      subst_add_eq_add (𝗣𝗔 : ArithmeticTheory) _ _ _ _ ⨀! he ⨀!
        (Bootstrapping.Arithmetic.eq_refl (𝗣𝗔 : ArithmeticTheory) (𝕹 (1:V)))
    have h₂ := eq_trans h₁ (numeral_add (𝗣𝗔 : ArithmeticTheory) n (1:V))
    have hp := (Bootstrapping.tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔)
      (σ := (succTerm n + 𝕹 (1:V) ≐ 𝕹 (n+1)))).mp h₂
    simpa [succTerm,successorNumeral_succ] using hp

/-- Transport an actual proof, not merely valuation equality, into the
literal successor instance of an arbitrary internal one-place matrix. -/
theorem successor_instance_of_default {φ n : V} (hφ : IsSemiformula ℒₒᵣ 1 φ)
    (h : (𝗣𝗔 : ArithmeticTheory).Provable (substs1 ℒₒᵣ (numeral n) φ)) :
    (𝗣𝗔 : ArithmeticTheory).Provable (substs1 ℒₒᵣ (successorNumeral n) φ) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  let F : Bootstrapping.Semiformula V ℒₒᵣ 1 := ⟨φ,by simpa using hφ⟩
  let S := succTerm n
  let N : Bootstrapping.Term V ℒₒᵣ := 𝕹 n
  have hEq : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ S ≐ N :=
    (Bootstrapping.tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ := (S ≐ N))).mpr (native_numeral_eq n)
  have hRev := (Bootstrapping.Arithmetic.eq_symm (𝗣𝗔 : ArithmeticTheory) S N) ⨀! hEq
  have h₀ : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ F.subst ![N] :=
    (Bootstrapping.tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ := F.subst ![N])).mpr h
  have h₁ := Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) F N S ⨀! hRev ⨀! h₀
  exact (Bootstrapping.tprovable_iff_provable (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ := F.subst ![S])).mp h₁

end
end PropSnd.NumeralRule.NativeCheckedRejection
