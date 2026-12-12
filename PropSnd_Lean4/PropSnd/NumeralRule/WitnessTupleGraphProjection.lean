import PropSnd.NumeralRule.WitnessTupleGraphNative
import PropSnd.NumeralRule.NativeFixedNormalizeInstance
import Foundation.FirstOrder.Bootstrapping.DerivabilityCondition.D3

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.NumeralRule.NativeFixedNormalize PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
open Entailment Entailment.FiniteContext
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1600000
local instance paTupleArithProj : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
local instance eqTupleArithProj : (𝗘𝗤 : ArithmeticTheory) ⪯ 𝗣𝗔 :=
  Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
set_option quotPrecheck false in
local notation "𝓣" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) := Bootstrapping.Semiterm V ℒₒᵣ n
open private tupleGraphStd tupleGraphStd_eval from PropSnd.NumeralRule.WitnessTupleGraphNative
open private slotReplace witnessEq from PropSnd.NumeralRule.NativeFixedNormalizeInstance

private def projectedBodyStd : Semisentence ℒₒᵣ 5 :=
  (tupleGraphStd ⇜ ![#2,#0,#1]) ➝ (“#0 = #3” ⋏ “#1 = #4”)

private def projectedStd : Semisentence ℒₒᵣ 3 := ∀' ∀' projectedBodyStd
private def projectedAx : Sentence ℒₒᵣ := ∀' ∀' ∀' (adjoinDef.val ➝ projectedStd)

private theorem projectedBody_eval (w : Fin 5 → V) :
    Semiformula.Evalbm V w projectedBodyStd ↔ (w 2 = (w 0 ∷ w 1) → w 0=w 3 ∧ w 1=w 4) := by
  unfold projectedBodyStd
  have hg : Semiformula.Evalbm V w (tupleGraphStd ⇜ ![#2,#0,#1]) ↔ w 2=(w 0 ∷ w 1) := by
    change Semiformula.Eval (standardModel V) w Empty.elim (tupleGraphStd ⇜ ![#2,#0,#1]) ↔ _
    rw [Semiformula.eval_substs]
    exact tupleGraphStd_eval _
  simp [hg]

private theorem projected_PA : 𝗣𝗔 ⊢ projectedAx := by
  apply provable_of_models.{0}
  intro M _ _
  simp [projectedAx,projectedStd,models_iff,adjoin_defined.iff,projectedBody_eval]

private theorem replace_three_nums (A : F V 3) (t a b : V)
    (h : 𝓣 ⊢ A.subst ![𝕹 t,𝕹 a,𝕹 b]) : 𝓣 ⊢ A.subst ![SNum t,SNum a,SNum b] := by
  have f (i : Fin 3) (u : Bootstrapping.SemitermVec V ℒₒᵣ 3 0)
      (s : Bootstrapping.Term V ℒₒᵣ) : (fun j => if j=i then s else u j) =
      ![if (0:Fin 3)=i then s else u 0, if (1:Fin 3)=i then s else u 1, if (2:Fin 3)=i then s else u 2] := by
    funext j
    fin_cases j <;> rfl
  have h1 : 𝓣 ⊢ A.subst ![SNum t,𝕹 a,𝕹 b] := by
    have hh := slotReplace A (0:Fin 3) ![𝕹 t,𝕹 a,𝕹 b] _ _ (witnessEq t)
    simpa [f] using hh (by simpa [f] using h)
  have h2 : 𝓣 ⊢ A.subst ![SNum t,SNum a,𝕹 b] := by
    have hh := slotReplace A (1:Fin 3) ![SNum t,𝕹 a,𝕹 b] _ _ (witnessEq a)
    simpa [f] using hh (by simpa [f] using h1)
  have hh := slotReplace A (2:Fin 3) ![SNum t,SNum a,𝕹 b] _ _ (witnessEq b)
  simpa [f] using hh (by simpa [f] using h2)

theorem graph_successor_discharge (t a b : V) (h : t=(a ∷ b)) :
    𝓣 ⊢ (⌜projectedStd⌝ : F V 3).subst ![SNum t,SNum a,SNum b] := by
  have hd : 𝓣 ⊢ (⌜adjoinDef.val⌝ : F V 3).subst ![𝕹 t,𝕹 a,𝕹 b] := by
    have hs : Hierarchy 𝚺 1 adjoinDef.val := Hierarchy.of_zero adjoinDef.sigma_prop
    have he : Semiformula.Evalbm V ![t,a,b] adjoinDef.val := by simpa [adjoin_defined.iff] using h
    simpa [toNumVec,Function.comp_def] using bold_sigma_one_complete (𝗣𝗔 : ArithmeticTheory) hs he
  have hAx : 𝓣 ⊢ (⌜projectedAx⌝ : F V 0) :=
    (tprovable_iff_provable (T:=(𝗣𝗔 : ArithmeticTheory))).mpr (tuple_arithmetic_proof projected_PA)
  have hAx' : 𝓣 ⊢ ∀' ∀' ∀' ((⌜adjoinDef.val⌝ : F V 3) ➝ (⌜projectedStd⌝ : F V 3)) := by
    simpa [projectedAx] using hAx
  have hI := TProof.specialize₃! hAx' (𝕹 t) (𝕹 a) (𝕹 b)
  apply replace_three_nums
  exact (by simpa using hI : 𝓣 ⊢ ((⌜adjoinDef.val⌝ : F V 3).subst ![𝕹 t,𝕹 a,𝕹 b]) ➝
      ((⌜projectedStd⌝ : F V 3).subst ![𝕹 t,𝕹 a,𝕹 b])) ⨀ hd

theorem exact_graph_successor_discharge (t a b : V) (h : t=(a ∷ b)) :
    𝓣 ⊢ ∀' ∀' ((tupleGraphNative (V:=V)).subst ![(SNum t).bShift.bShift,#'0,#'1] ➝
      ((#'0 ≐ (SNum a).bShift.bShift) ⋏ (#'1 ≐ (SNum b).bShift.bShift))) := by
  have shape : (⌜projectedBodyStd⌝ : F V 5) =
      (tupleGraphNative (V:=V)).subst ![#'2,#'0,#'1] ➝ ((#'0 ≐ #'3) ⋏ (#'1 ≐ #'4)) := by
    simp [projectedBodyStd,tupleGraphNative,Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb]
    congr 1
    funext i
    fin_cases i <;> rfl
  change 𝓣 ⊢ ∀' ∀' _
  have hf := graph_successor_discharge t a b h
  unfold projectedStd at hf
  rw [LCWQIsoGödelQuote.all,LCWQIsoGödelQuote.all,shape] at hf
  simpa [Bootstrapping.Semiformula.substs_substs, Bootstrapping.SemitermVec.q,
    Matrix.vecHead,Matrix.vecTail] using hf

private def zeroTupleSlots : Fin 3 → ClosedSemiterm ℒₒᵣ 2 :=
  ![FirstOrder.Semiterm.func (Language.ORing.Func.zero : (ℒₒᵣ).Func 0) ![],#0,#1]
private def zeroGraphBody : Semisentence ℒₒᵣ 2 := ∼ (tupleGraphStd ⇜ zeroTupleSlots)
private def zeroGraphSentence : Sentence ℒₒᵣ := ∀' ∀' zeroGraphBody

private theorem zero_graph_PA : 𝗣𝗔 ⊢ zeroGraphSentence := by
  apply provable_of_models.{0}
  intro M _ _
  have h (w : Fin 2 → M) :
      Semiformula.Eval (standardModel M) w Empty.elim (tupleGraphStd ⇜ zeroTupleSlots) ↔ 0=(w 0 ∷ w 1) := by
    rw [Semiformula.eval_substs]
    exact tupleGraphStd_eval _
  simp [models_iff,zeroGraphSentence,zeroGraphBody,h,_root_.eq_comm]

theorem exact_graph_zero :
    𝓣 ⊢ ∀' ∀' (∼ ((tupleGraphNative (V:=V)).subst ![(SNum (0:V)).bShift.bShift,#'0,#'1])) := by
  have H : 𝓣 ⊢ (⌜zeroGraphSentence⌝ : F V 0) :=
    (tprovable_iff_provable (T:=(𝗣𝗔 : ArithmeticTheory))).mpr (tuple_arithmetic_proof zero_graph_PA)
  have shape : (⌜zeroGraphBody⌝ : F V 2) =
      ∼ ((tupleGraphNative (V:=V)).subst ![(SNum (0:V)).bShift.bShift,#'0,#'1]) := by
    simp [zeroGraphBody,tupleGraphNative,Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,zeroTupleSlots]
    congr 1
    funext i
    fin_cases i <;> try rfl
    apply Bootstrapping.Semiterm.ext
    change nativeZero = termBShift ℒₒᵣ (termBShift ℒₒᵣ (PropSnd.Definability.successorNumeral (0:V)))
    rw [PropSnd.Definability.successorNumeral_termBShift,PropSnd.Definability.successorNumeral_termBShift,
      PropSnd.Definability.successorNumeral_zero,nativeZero_eq]
  simpa [zeroGraphSentence,shape] using H

end
end PropSnd.NumeralRule.WitnessTable
