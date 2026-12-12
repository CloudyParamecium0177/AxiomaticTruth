import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeFixedFormulaQuote
import PropSnd.NumeralRule.NativeNumeralEquality
import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Coding

namespace PropSnd.NumeralRule.NativeFixedNormalize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability PropSnd.Witness NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def reject : Bootstrapping.Semiformula V ℒₒᵣ 3 :=
  ⌜NativeCheckedRejection.rejectProof.val⌝
def norm : Bootstrapping.Semiformula V ℒₒᵣ 3 :=
  ⌜normalFormula NativeCheckedRejection.rejectProof.val⌝

theorem normalized_specialization (d K w : Bootstrapping.Term V ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (reject.subst ![d,K,w] ⭤ norm.subst ![d,K,w]) := by
  have ht : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (∀' ∀' ∀' (reject ⭤ norm)) := by
    have h := Bootstrapping.tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)
      (σ := (∀' ∀' ∀' (NativeCheckedRejection.rejectProof.val ⭤
        normalFormula NativeCheckedRejection.rejectProof.val)))
    simpa [reject,norm] using h.mpr ⟨⌜rejectionNormalize.get⌝, proof_of_quote_proof _⟩
  simpa using Bootstrapping.TProof.specialize₃! ht d K w

theorem rejection_normalized_default (d K w : V)
    (h : ¬ FinitePAProof.Proof (encodePremises K) d (encodeFormula w)) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (norm (V:=V)).subst ![𝕹 d,𝕹 K,𝕹 w] := by
  have hR : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (reject (V:=V)).subst ![𝕹 d,𝕹 K,𝕹 w] := by
    simpa [reject,toNumVec,Function.comp_def] using
      NativeCheckedRejection.native_rejection_instance (V:=V) ![d,K,w] h
  exact (iff_of_E! (normalized_specialization (𝕹 d) (𝕹 K) (𝕹 w))).mp hR

def SNum (s : V) : Bootstrapping.Term V ℒₒᵣ := ⟨successorNumeral s,successorNumeral_closed s⟩

private theorem witnessEq (s : V) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ 𝕹 s ≐ SNum s := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  have h : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ SNum s ≐ 𝕹 s :=
    (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔) (σ:=SNum s ≐ 𝕹 s)).mpr
      (NativeCheckedRejection.native_numeral_eq s)
  exact Bootstrapping.Arithmetic.eq_symm (𝗣𝗔 : ArithmeticTheory) _ _ ⨀! h

private theorem slotReplace (φ : Bootstrapping.Semiformula V ℒₒᵣ n)
    (i : Fin n) (u : Bootstrapping.SemitermVec V ℒₒᵣ n 0)
    (t s : Bootstrapping.Term V ℒₒᵣ)
    (he : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ t ≐ s)
    (h : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ φ.subst (fun j => if j=i then t else u j)) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ φ.subst (fun j => if j=i then s else u j) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  let a : Bootstrapping.SemitermVec V ℒₒᵣ n 1 := fun j =>
    if j=i then Bootstrapping.Semiterm.bvar 0 else (u j).bShift
  have e (r : Bootstrapping.Term V ℒₒᵣ) :
      (φ.subst a).subst ![r] = φ.subst (fun j => if j=i then r else u j) := by
    rw [Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
    congr 1
    funext j
    by_cases hj : j=i <;> simp [a,hj]
  rw [←e _] at h ⊢
  exact Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) (φ.subst a) t s ⨀! he ⨀! h

theorem rejection_normalized_successor (d K w : V)
    (h : ¬ FinitePAProof.Proof (encodePremises K) d (encodeFormula w)) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (norm (V:=V)).subst ![SNum d,SNum K,SNum w] := by
  have h0 := rejection_normalized_default d K w h
  have f (i : Fin 3) (u : Bootstrapping.SemitermVec V ℒₒᵣ 3 0)
      (t : Bootstrapping.Term V ℒₒᵣ) : (fun j => if j=i then t else u j) =
      ![if (0:Fin 3)=i then t else u 0, if (1:Fin 3)=i then t else u 1, if (2:Fin 3)=i then t else u 2] := by
    funext j
    fin_cases j <;> rfl
  have h1 : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (norm (V:=V)).subst ![SNum d,𝕹 K,𝕹 w] := by
    have hh := slotReplace (norm (V:=V)) (0:Fin 3) ![𝕹 d,𝕹 K,𝕹 w] _ _ (witnessEq d)
    simpa [f] using hh (by simpa [f] using h0)
  have h2 : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (norm (V:=V)).subst ![SNum d,SNum K,𝕹 w] := by
    have hh := slotReplace (norm (V:=V)) (1:Fin 3) ![SNum d,𝕹 K,𝕹 w] _ _ (witnessEq K)
    simpa [f] using hh (by simpa [f] using h1)
  have hh := slotReplace (norm (V:=V)) (2:Fin 3) ![SNum d,SNum K,𝕹 w] _ _ (witnessEq w)
  simpa [f] using hh (by simpa [f] using h2)

theorem rejection_literal_instance (d K w : V)
    (h : ¬ FinitePAProof.Proof (encodePremises K) d (encodeFormula w)) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (encodeFormula (qf 3 ![Code.num d,Code.num K,Code.num w] NativeCheckedRejection.rejectProof.val)) := by
  have e := encode_qf_successor 3 ![d,K,w] NativeCheckedRejection.rejectProof.val
  have ev : (fun i => Code.num (![d,K,w] i)) = ![Code.num d,Code.num K,Code.num w] := by
    funext i
    fin_cases i <;> rfl
  rw [ev] at e
  rw [e]
  have hp := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp
    (rejection_normalized_successor d K w h)
  have hv : (fun i : Fin 3 => SNum (![d,K,w] i)) = ![SNum d,SNum K,SNum w] := by
    funext i
    fin_cases i <;> rfl
  simpa only [SNum, norm, ←hv] using hp

end
end PropSnd.NumeralRule.NativeFixedNormalize
