import PropSnd.NumeralRule.NativeLobBaseD2
import PropSnd.NumeralRule.NativeLobBaseD3
import PropSnd.NumeralRule.NativeInRangeCertificate
import PropSnd.NumeralRule.NativeLobBaseIntrospection

namespace PropSnd.NumeralRule.NativeLobFixedInstances
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode
open NativeFixedNormalize NativeLobBaseD2 NativeGuardRecognition
open scoped LO.FirstOrder.Arithmetic
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
noncomputable section
set_option maxHeartbeats 1200000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def N0 (K p : V) : Bootstrapping.Formula V ℒₒᵣ :=
  (⌜normalFormula (stage namedProvability 0)⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst
    ![SNum K,SNum p]

open private qfVal from PropSnd.NumeralRule.NativeLobBaseIntrospection in
open private literal_zero from PropSnd.NumeralRule.NativeNegativeBase in
theorem N0_val (K p : V) : (N0 K p).val = encodeFormula (Internal.atCode namedProvability 0 K p) := by
  rw [literal_zero,qfVal]
  rfl

private theorem standardNormalize₃ (φ : Semisentence ℒₒᵣ 3) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' (φ ⭤ normalFormula φ) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' (φ ⭤ normalFormula φ))
  simp [normalFormula_eval]

private theorem normalizeIII (φ : Semisentence ℒₒᵣ 3) (a b c : Bootstrapping.Term V ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ((⌜φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![a,b,c] ⭤
      (⌜normalFormula φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![a,b,c]) := by
  have ht : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' ∀' ∀' (φ ⭤ normalFormula φ)⌝ : Bootstrapping.Semiformula V ℒₒᵣ 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜(standardNormalize₃ φ).get⌝,proof_of_quote_proof _⟩
  have ht' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ ∀' ∀' ∀'
      ((⌜φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3) ⭤ ⌜normalFormula φ⌝) := by simpa using ht
  simpa using TProof.specialize₃! ht' a b c

open private slotReplace witnessEq from PropSnd.NumeralRule.NativeFixedNormalizeInstance in
theorem sigmaIII {φ : Semisentence ℒₒᵣ 3} (hφ : Hierarchy 𝚺 1 φ) (a b c : V)
    (h : Semiformula.Evalbm V ![a,b,c] φ) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜normalFormula φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![SNum a,SNum b,SNum c] := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  let N : Bootstrapping.Semiformula V ℒₒᵣ 3 := ⌜normalFormula φ⌝
  have hd : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![𝕹 a,𝕹 b,𝕹 c] := by
    simpa [toNumVec] using bold_sigma_one_complete (𝗣𝗔 : ArithmeticTheory) hφ h
  have h₀ : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ N.subst ![𝕹 a,𝕹 b,𝕹 c] :=
    (iff_of_E! (normalizeIII φ (𝕹 a) (𝕹 b) (𝕹 c))).mp hd
  have vrep (i : Fin 3) (u : Bootstrapping.SemitermVec V ℒₒᵣ 3 0) (t : Bootstrapping.Term V ℒₒᵣ) :
      (fun j => if j=i then t else u j) =
      ![if (0:Fin 3)=i then t else u 0,if (1:Fin 3)=i then t else u 1,
        if (2:Fin 3)=i then t else u 2] := by
    funext j
    fin_cases j <;> rfl
  have h₁ : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ N.subst ![SNum a,𝕹 b,𝕹 c] := by
    have hr := slotReplace N (0:Fin 3) ![𝕹 a,𝕹 b,𝕹 c] _ _ (witnessEq a)
    simpa [vrep] using hr (by simpa [vrep] using h₀)
  have h₂ : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ N.subst ![SNum a,SNum b,𝕹 c] := by
    have hr := slotReplace N (1:Fin 3) ![SNum a,𝕹 b,𝕹 c] _ _ (witnessEq b)
    simpa [vrep] using hr (by simpa [vrep] using h₁)
  have hr := slotReplace N (2:Fin 3) ![SNum a,SNum b,𝕹 c] _ _ (witnessEq c)
  simpa [vrep,N] using hr (by simpa [vrep] using h₂)

def I0 (r p q : V) : Bootstrapping.Formula V ℒₒᵣ :=
  (⌜normalFormula NativeLobBaseD2.impGraph⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst
    ![SNum r,SNum p,SNum q]

private def impSigma : 𝚺₁.Semisentence 3 :=
  .mkSigma “z a b. ∃ t, !pairDef t a b ∧ !impProgram.graph z t”

theorem I0_instance (p q : V) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ I0 (imp p q) p q := by
  have hform : impSigma.val = NativeLobBaseD2.impGraph := rfl
  have hs : Hierarchy 𝚺 1 NativeLobBaseD2.impGraph := by
    rw [←hform]
    cases impSigma with | mkSigma _ h => exact h
  apply sigmaIII hs
  simp [NativeLobBaseD2.impGraph,impProgram]

def G0 (q K p : V) : Bootstrapping.Formula V ℒₒᵣ :=
  (⌜normalFormula NativeLobBaseD3.atZeroGraph⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst
    ![SNum q,SNum K,SNum p]

private def atSigma : 𝚺₁.Semisentence 3 :=
  .mkSigma “q K p. ∃ t, !pairDef t K p ∧ !NativeLobBaseD3.atZeroProgram.graph q t”

theorem G0_instance (K p : V) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ G0 (Internal.atCode namedProvability 0 K p) K p := by
  have hform : atSigma.val = NativeLobBaseD3.atZeroGraph := rfl
  have hs : Hierarchy 𝚺 1 NativeLobBaseD3.atZeroGraph := by
    rw [←hform]
    cases atSigma with | mkSigma _ h => exact h
  apply sigmaIII hs
  simp [NativeLobBaseD3.atZeroGraph,NativeLobBaseD3.atZeroProgram]

end
end PropSnd.NumeralRule.NativeLobFixedInstances
