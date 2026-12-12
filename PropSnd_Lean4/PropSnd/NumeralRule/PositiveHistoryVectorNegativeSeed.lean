import PropSnd.NumeralRule.NativeNegativeBase
import PropSnd.NumeralRule.NativeInRangeCertificate
import PropSnd.NumeralRule.PositiveHistoryInitGuard
import PropSnd.NumeralRule.InternalRankBaseTransport

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.Definability NativeAbstraction NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
noncomputable local instance vectorNegativeZeroDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₒᵣ)
set_option maxRecDepth 3500
set_option maxHeartbeats 2200000

private abbrev G : Semisentence ℒₒᵣ 2 := vectorToSeqP.graph.val
private abbrev A : Semisentence ℒₒᵣ 2 := stage namedProvability 0
private abbrev B : Semisentence ℒₒᵣ 2 := stage vectorNamedProvability 0

private def zeroVectorTransfer : Sentence ℒₒᵣ :=
  “∀ K J p, !(normalFormula G) J K → (¬!(normalFormula A) J p → ¬!(normalFormula B) K p)”

private theorem vNat (v : Fin 2 → V) :
    Semiformula.Evalbm V v G ↔ v 0 = vectorToSeq (v 1) := by
  simp [G,vectorToSeq,(vectorToSeqP.impl (V:=V)).spec.iff]

private theorem zeroVectorTransfer_PA : (𝗣𝗔 : ArithmeticTheory) ⊢ zeroVectorTransfer := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] zeroVectorTransfer
  simp [zeroVectorTransfer]
  intro k j p hG hA hB
  have evG : (fun i => FirstOrder.Semiterm.val (standardModel M) ![p,j,k] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 3), #2] i)) = ![j,k] := by
    funext i; fin_cases i <;> rfl
  have evA : (fun i => FirstOrder.Semiterm.val (standardModel M) ![p,j,k] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 3), #0] i)) = ![j,p] := by
    funext i; fin_cases i <;> rfl
  have evB : (fun i => FirstOrder.Semiterm.val (standardModel M) ![p,j,k] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 3), #0] i)) = ![k,p] := by
    funext i; fin_cases i <;> rfl
  rw [evG] at hG
  rw [evA] at hA
  rw [evB] at hB
  have e := (vNat ![j,k]).mp ((normalFormula_eval _ _).mp hG)
  change j = vectorToSeq k at e
  have hb := (eval_stage vectorNamedProvability 0 k p).mp ((normalFormula_eval _ _).mp hB)
  apply hA
  apply (normalFormula_eval _ _).mpr
  apply (eval_stage namedProvability 0 j p).mpr
  exact ⟨hb.1,(namedProvability_exact ![j,p]).mpr (e.symm ▸ (vectorNamedProvability_exact ![k,p]).mp hb.2)⟩

open private replace_slot0 from PropSnd.NumeralRule.NativeNegativeBase
private theorem literalZero (base : Semisentence ℒₒᵣ 2) (K p : V) :
    Internal.atCode base 0 K p = qf 3 ![num K,num p] (stage base 0) := by
  rw [Internal.atCode,Internal.template_zero,replace_slot0]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem literalZeroNative (base : Semisentence ℒₒᵣ 2) (K p : V) :
    encodeFormula (Internal.atCode base 0 K p) =
      ((⌜normalFormula (stage base 0)⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum p]).val := by
  have e := encode_qf_successor 3 ![K,p] (stage base 0)
  have ev : (fun i => num (![K,p] i)) = ![num K,num p] := by
    funext i; fin_cases i <;> rfl
  rw [ev] at e
  rw [literalZero,e]
  rfl

open private trueSigmaPair from PropSnd.NumeralRule.NativeInRangeCertificate in
theorem vectorZero_negative_ordinary (K p : V) :
    VBase K (Code.imp (Code.neg (Internal.atCode namedProvability 0 (vectorToSeq K) p))
      (Code.neg (Internal.atCode vectorNamedProvability 0 K p))) := by
  let J := vectorToSeq K
  let T := (𝗣𝗔 : ArithmeticTheory)
  have hs : Hierarchy 𝚺 1 G := by
    change Hierarchy 𝚺 1 vectorToSeqP.graph.val
    cases vectorToSeqP.graph with | mkSigma _ h => exact h
  have hG := trueSigmaPair hs J K ((vNat ![J,K]).mpr rfl)
  have ev : (fun i => num (![J,K] i)) = ![num J,num K] := by
    funext i; fin_cases i <;> rfl
  have hgEq := encode_qf_successor 3 ![J,K] G
  rw [ev] at hgEq
  rw [hgEq] at hG
  have gIn : T.internalize V ⊢
    ((⌜normalFormula G⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum J,SNum K]) :=
    (tprovable_iff_provable (L:=ℒₒᵣ) (T:=T)).mpr hG
  have hPA : T.internalize V ⊢ (⌜zeroVectorTransfer⌝ : Bootstrapping.Semiformula V ℒₒᵣ 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=T)).mpr
      ⟨⌜zeroVectorTransfer_PA.get⌝,proof_of_quote_proof _⟩
  have hPA' : T.internalize V ⊢ ∀' ∀' ∀'
      (((⌜normalFormula G⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![#'1,#'2]) ➝
       (∼((⌜normalFormula A⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![#'1,#'0]) ➝
        ∼((⌜normalFormula B⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![#'2,#'0]))) := by
    apply Nonempty.map _ hPA
    have e : (⌜zeroVectorTransfer⌝ : Bootstrapping.Semiformula V ℒₒᵣ 0) =
       ∀' ∀' ∀' (((⌜normalFormula G⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![#'1,#'2]) ➝
       (∼((⌜normalFormula A⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![#'1,#'0]) ➝
        ∼((⌜normalFormula B⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![#'2,#'0]))) := by
      simp [zeroVectorTransfer,Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb]
      refine ⟨?_,?_,?_⟩ <;> congr 1 <;> (funext i; fin_cases i <;> rfl)
    exact fun H => e ▸ H
  let na := (⌜normalFormula A⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum J,SNum p]
  let nb := (⌜normalFormula B⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum p]
  have hI : T.internalize V ⊢ ∼na ➝ ∼nb := by
    have H := TProof.specialize₃! hPA' (SNum p) (SNum J) (SNum K)
    exact (by simpa [na,nb,Bootstrapping.Semiformula.substs_substs] using H :
      T.internalize V ⊢ ((⌜normalFormula G⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum J,SNum K]) ➝
        (∼na ➝ ∼nb)) ⨀ gIn
  have hC := (tprovable_iff_provable (L:=ℒₒᵣ) (T:=T)).mp hI
  apply (vector_base_iff _ _).mpr
  have eq : encodeFormula (Code.imp (Code.neg (Internal.atCode namedProvability 0 J p))
      (Code.neg (Internal.atCode vectorNamedProvability 0 K p))) = (∼na ➝ ∼nb).val := by
    let X := Internal.atCode namedProvability 0 J p
    let Y := Internal.atCode vectorNamedProvability 0 K p
    have ea : encodeComplement (Code.neg X) = encodeFormula X := by
      simp [encodeFormula,encodeComplement,formulaPair_neg]
    have eb : encodeFormula (Code.neg Y) = Bootstrapping.neg ℒₒᵣ (encodeFormula Y) := by
      rw [←(encode_signed Y).2.2]
      simp [encodeFormula,encodeComplement,formulaPair_neg]
    change encodeFormula (Code.imp (Code.neg X) (Code.neg Y)) = _
    rw [encode_imp,ea,eb,literalZeroNative namedProvability J p,literalZeroNative vectorNamedProvability K p]
    simp [Bootstrapping.Semiformula.imp_def,na,nb]
  change FinitePAProof.Provable _ (encodeFormula (Code.imp (Code.neg (Internal.atCode namedProvability 0 J p))
      (Code.neg (Internal.atCode vectorNamedProvability 0 K p))))
  rw [eq]
  obtain ⟨code,h⟩ := hC
  exact ⟨code,FinitePAProof.native_PA_proof_in_extension h⟩

/-- The named seed gives the actual vector stage-zero negative lift only
after a proof of the implication between the distinct literal negations. -/
theorem truth_rank_negative_vector_zero {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (K p : V) (hp : Sent p) :
    ¬T (Internal.atCode vectorNamedProvability 0 K p) →
    T (Internal.atCode vectorNamedProvability 1 K
      (Code.neg (Internal.atCode vectorNamedProvability 0 K p))) := by
  intro H
  let J := vectorToSeq K
  let a := Code.neg (Internal.atCode namedProvability 0 J p)
  let b := Code.neg (Internal.atCode vectorNamedProvability 0 K p)
  have hb : ¬ Semiformula.Evalbm V ![J,p] namedProvability := by
    intro h
    have hv := (vectorNamedProvability_exact ![K,p]).mpr ((namedProvability_exact ![J,p]).mp h)
    exact H (by simpa only [Nat.cast_zero] using
      (Internal.truth_atCode_standard cl vectorNamedProvability 0 K p).mpr ⟨hp,hv⟩)
  have QaNative := NativeNegativeBase.negativeZero J p hb
  have Qa : T (Internal.atCode namedProvability 1 J a) := by
    simpa only [Nat.cast_one] using (Internal.truth_atCode_standard cl namedProvability 1 J a).mpr
      ((eval_stage namedProvability 1 J a).mp QaNative)
  have hBase (w : V) : Semiformula.Evalbm V ![J,w] namedProvability →
      Semiformula.Evalbm V ![K,w] vectorNamedProvability :=
    fun H => (vectorNamedProvability_exact ![K,w]).mpr ((namedProvability_exact ![J,w]).mp H)
  have Hq := Internal.truth_atCode_transport_base cl θ namedProvability vectorNamedProvability J K 1
    (fun w _ => hBase w) a Qa
  have ha : Sent a := sentNeg _ (Internal.sent_atCode namedProvability 0 J p)
  have hbs : Sent b := sentNeg _ (Internal.sent_atCode vectorNamedProvability 0 K p)
  rw [← zero_add (1:V)] at Hq ⊢
  exact truth_rank_succ_postcompose cl K 0 a b ha hbs (vectorZero_negative_ordinary K p) Hq

end
end PropSnd.NumeralRule.PositiveHistory
