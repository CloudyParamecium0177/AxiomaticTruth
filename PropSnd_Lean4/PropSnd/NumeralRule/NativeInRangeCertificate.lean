import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeFixedNormalizeInstance
import PropSnd.NumeralRule.Internal
import PropSnd.NumeralRule.FinitePAMonotone

namespace PropSnd.NumeralRule.NativeInRangeCertificate
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def instanceP := Program.replace .zero (.num (.snd .arg)) (.fst .arg)

private def graphSigma : 𝚺₁.Semisentence 3 :=
  .mkSigma “z m x. ∃ t, !pairDef t m x ∧ !instanceP.graph z t”

private def inRangeSigma : 𝚺₁.Semisentence 2 :=
  .mkSigma “m u. ∃ x, !graphSigma u m x”

theorem range_formula_identity : inRangeSigma.val = Internal.inRange := rfl

private theorem pairNormalize (φ : Semisentence ℒₒᵣ 2) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' (φ ⭤ normalFormula φ) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' (φ ⭤ normalFormula φ))
  simp [normalFormula_eval]

private theorem pairSpecialize (φ : Semisentence ℒₒᵣ 2) (a b : Bootstrapping.Term V ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ((⌜φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![a,b] ⭤
      (⌜normalFormula φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![a,b]) := by
  have ht : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' ∀' (φ ⭤ normalFormula φ)⌝ : Bootstrapping.Semiformula V ℒₒᵣ 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜(pairNormalize φ).get⌝,proof_of_quote_proof _⟩
  have ht' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ ∀' ∀'
      ((⌜φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2) ⭤ ⌜normalFormula φ⌝) := by simpa using ht
  simpa using TProof.specialize₂! ht' a b

open private slotReplace witnessEq from PropSnd.NumeralRule.NativeFixedNormalizeInstance in
private theorem trueSigmaPair {φ : Semisentence ℒₒᵣ 2} (hφ : Hierarchy 𝚺 1 φ) (m u : V)
    (h : Semiformula.Evalbm V ![m,u] φ) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (qf 3 ![num m,num u] φ)) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  let N : Bootstrapping.Semiformula V ℒₒᵣ 2 := ⌜normalFormula φ⌝
  have hd := bold_sigma_one_complete (𝗣𝗔 : ArithmeticTheory) hφ h
  have hd' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
    (⌜φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![𝕹 m,𝕹 u] := by
    simpa [toNumVec] using hd
  have ih : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ N.subst ![𝕹 m,𝕹 u] :=
    (iff_of_E! (pairSpecialize φ (𝕹 m) (𝕹 u))).mp hd'
  have first (v : Bootstrapping.SemitermVec V ℒₒᵣ 2 0) (t : Bootstrapping.Term V ℒₒᵣ) :
      (fun j => if j=(0:Fin 2) then t else v j) = ![t,v 1] := by
    funext i
    fin_cases i <;> rfl
  have second (v : Bootstrapping.SemitermVec V ℒₒᵣ 2 0) (t : Bootstrapping.Term V ℒₒᵣ) :
      (fun j => if j=(1:Fin 2) then t else v j) = ![v 0,t] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ N.subst ![SNum m,𝕹 u] := by
    have hp := slotReplace N (0:Fin 2) ![𝕹 m,𝕹 u] _ _ (witnessEq m)
    simpa [first] using hp (by simpa [first] using ih)
  have h₂ : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ N.subst ![SNum m,SNum u] := by
    have hp := slotReplace N (1:Fin 2) ![SNum m,𝕹 u] _ _ (witnessEq u)
    simpa [second] using hp (by simpa [second] using h₁)
  have hp := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp h₂
  have e := encode_qf_successor 3 ![m,u] φ
  have ev : (fun i => num (![m,u] i)) = ![num m,num u] := by
    funext i
    fin_cases i <;> rfl
  rw [ev] at e
  rw [e]
  exact hp

theorem range_native_instance (m u x : V) (h : u = replace 0 (num x) m) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (qf 3 ![num m,num u] Internal.inRange)) := by
  have hs : Hierarchy 𝚺 1 Internal.inRange := by
    rw [←range_formula_identity]
    cases inRangeSigma with | mkSigma _ hp => exact hp
  apply trueSigmaPair hs
  simpa [Internal.inRange] using (show ∃ a : V, u = replace 0 (num a) m from ⟨x,h⟩)

end
end PropSnd.NumeralRule.NativeInRangeCertificate
