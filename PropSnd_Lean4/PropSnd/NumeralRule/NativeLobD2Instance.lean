import PropSnd.NumeralRule.NativeLobFixedInstances
import PropSnd.NumeralRule.NativeRankOneTransport
import Foundation.Meta.ClProver

namespace PropSnd.NumeralRule.NativeLobD2Instance
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode
open NativeFixedNormalize NativeLobBaseD2 NativeLobFixedInstances NativeGuardRecognition
open scoped LO.FirstOrder.Arithmetic
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1200000

def S0 (p : V) : Bootstrapping.Formula V ℒₒᵣ :=
  (⌜normalFormula sentenceDef⌝ : Bootstrapping.Semiformula V ℒₒᵣ 1).subst ![SNum p]

private theorem sentenceNormalize : (𝗣𝗔 : ArithmeticTheory) ⊢
    ∀' (sentenceSigma.val ⭤ normalFormula sentenceDef) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,sentenceSigma_exact,normalFormula_eval,eval_sentence]

open private slotReplace witnessEq from PropSnd.NumeralRule.NativeFixedNormalizeInstance in
theorem S0_instance (p : V) (hp : Sent p) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ S0 p := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  let R : Bootstrapping.Semiformula V ℒₒᵣ 1 := ⌜sentenceSigma.val⌝
  have hSigma : Hierarchy 𝚺 1 sentenceSigma.val := by
    cases sentenceSigma with | mkSigma _ h => exact h
  have hR : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ R.subst ![𝕹 p] := by
    simpa [R,toNumVec,Matrix.constant_eq_singleton] using
      bold_sigma_one_complete (𝗣𝗔 : ArithmeticTheory) hSigma ((sentenceSigma_exact ![p]).mpr hp)
  have hR' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ R.subst ![SNum p] := by
    have hv (t : Bootstrapping.Term V ℒₒᵣ) :
        (fun i : Fin 1 => if i = 0 then t else (![𝕹 p] i)) = ![t] := by
      funext i
      fin_cases i
      rfl
    have h := slotReplace R (0:Fin 1) ![𝕹 p] _ _ (witnessEq p)
    simpa [hv] using h (by simpa [hv] using hR)
  have hf : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' (sentenceSigma.val ⭤ normalFormula sentenceDef)⌝ : Bootstrapping.Formula V ℒₒᵣ) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜sentenceNormalize.get⌝,proof_of_quote_proof _⟩
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ∀' (R ⭤ (⌜normalFormula sentenceDef⌝ : Bootstrapping.Semiformula V ℒₒᵣ 1)) := by
    simpa [R] using hf
  have ht : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (R.subst ![SNum p]) ⭤ S0 p := by
    simpa [S0] using TProof.specialize! h' (SNum p)
  exact (iff_of_E! ht).mp hR'

private abbrev J : Semisentence ℒₒᵣ 3 := normalFormula NativeLobBaseD2.impGraph
private abbrev P : Semisentence ℒₒᵣ 2 := normalFormula (stage namedProvability 0)
private abbrev S : Semisentence ℒₒᵣ 1 := normalFormula sentenceDef

private def d2Matrix : Semisentence ℒₒᵣ 4 :=
  “r q p K. !S q → !J r p q → !P K r → !P K p → !P K q”

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
private theorem specializeDistribution (s : Semisentence ℒₒᵣ 1) (j : Semisentence ℒₒᵣ 3)
    (f : Semisentence ℒₒᵣ 2) (K p q r : Bootstrapping.Term V ℒₒᵣ)
    (h : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀'
      (“r q p K. !s q → !j r p q → !f K r → !f K p → !f K q”)) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜s⌝ : Bootstrapping.Semiformula V ℒₒᵣ 1).subst ![q] ➝
      (⌜j⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![r,p,q] ➝
      (⌜f⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![K,r] ➝
      (⌜f⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![K,p] ➝
      (⌜f⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![K,q] := by
  let body : Semisentence ℒₒᵣ 4 := “r q p K. !s q → !j r p q → !f K r → !f K p → !f K q”
  have hex : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' body := h
  have hf : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' ∀' ∀' ∀' body⌝ : Bootstrapping.Formula V ℒₒᵣ) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜hex.get⌝,proof_of_quote_proof _⟩
  have hf' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ∀' ∀' ∀' ∀' (⌜body⌝ : Bootstrapping.Semiformula V ℒₒᵣ 4) := by simpa using hf
  simpa [body,quoteSubst,Bootstrapping.Semiformula.substs_substs,
    FirstOrder.Semiterm.empty_typed_quote_bvar,Matrix.comp_vecCons',Matrix.vecHead,Matrix.vecTail,Fin.succ]
    using TProof.specialize₄! hf' r q p K

theorem literalD2 (K p q : V) (hq : Sent q) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ N0 K (imp p q) ➝ N0 K p ➝ N0 K q := by
  let r := imp p q
  have hs := specializeDistribution S J P (SNum K) (SNum p) (SNum q) (SNum r) paRankZeroD2
  exact hs ⨀! S0_instance q hq ⨀! I0_instance p q

end
end PropSnd.NumeralRule.NativeLobD2Instance
