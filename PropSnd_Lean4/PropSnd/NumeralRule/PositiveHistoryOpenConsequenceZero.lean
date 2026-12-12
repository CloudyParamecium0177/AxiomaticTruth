import PropSnd.NumeralRule.PositiveHistoryOpenConsequenceStep

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.WitnessVectorBase
open PropSnd.Definability NativeFixedNormalize NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance openConsequenceZeroDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

private abbrev V0 : Semisentence ℒₒᵣ 2 := normalFormula (stage vectorNamedProvability 0)

private def zeroConsequenceBody : Semisentence ℒₒᵣ 4 :=
  “p q a K. !(normalFormula vectorNamedProvability) K a → !(normalFormula sentenceDef) q →
    !(normalFormula vectorImpGraph) a p q → !V0 K p → !V0 K q”

private theorem pa_zeroConsequence :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' zeroConsequenceBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' zeroConsequenceBody)
  simp [zeroConsequenceBody,normalFormula_eval]
  intro K a q p hA hq hG hP
  have eA : (fun j => FirstOrder.Semiterm.val (standardModel M) ![p,q,a,K] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4),#2] j)) = ![K,a] := by
    funext j; fin_cases j <;> rfl
  have eG : (fun j => FirstOrder.Semiterm.val (standardModel M) ![p,q,a,K] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 4),#0,#1] j)) = ![a,p,q] := by
    funext j; fin_cases j <;> rfl
  have eP : (fun j => FirstOrder.Semiterm.val (standardModel M) ![p,q,a,K] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4),#0] j)) = ![K,p] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![p,q,a,K] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4),#1] j)) = ![K,q] := by
    funext j; fin_cases j <;> rfl
  rw [eA] at hA
  rw [eG,vectorImpGraph_read] at hG
  rw [eP] at hP
  rw [eQ]
  exact (eval_stage vectorNamedProvability 0 K q).mpr
    ⟨hq,vector_base_mp (hG ▸ hA) ((eval_stage vectorNamedProvability 0 K p).mp hP).2⟩

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem vectorZero_open (K : V) :
    oneMatrix 0 (Internal.template vectorNamedProvability 0 K) =
      (⌜V0⌝ : F V 2).subst ![(SNum K).bShift,#'0] := by
  apply Bootstrapping.Semiformula.ext
  change capFormula 0 [0] (encodeFormula (Internal.template vectorNamedProvability 0 K)) = _
  rw [Internal.template_zero]
  apply encode_qf_captured
  · intro i
    fin_cases i
    · exact Or.inl ⟨K,rfl⟩
    · exact Or.inr ⟨0,by simp [bname],rfl⟩
  · intro i
    fin_cases i
    · change termBShift ℒₒᵣ (SNum K).val = capTerm 0 [0] (encodeTerm (num K))
      simp [SNum,encode_numeral]
    · simp [capTerm,Bootstrapping.Semiterm.bvar]

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
set_option maxHeartbeats 1500000 in
theorem native_open_consequence_zero (K : V) :
    𝓣open ⊢ openConsequence K (Internal.template vectorNamedProvability 0 K) := by
  let B : F V 4 := ⌜zeroConsequenceBody⌝
  have hp : 𝓣open ⊢ (⌜∀' ∀' ∀' ∀' zeroConsequenceBody⌝ : F V 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜pa_zeroConsequence.get⌝,proof_of_quote_proof _⟩
  have h : 𝓣open ⊢ ∀' ∀' ∀' ∀' B := by simpa [B] using hp
  have hs := TProof.specialize! (φ:=∀' ∀' ∀' B) h (SNum K)
  have ht : 𝓣open ⊢ ∀' ∀' ∀' (B.subst ![#'0,#'1,#'2,(SNum K).bShift.bShift.bShift]) := by
    simpa [Bootstrapping.SemitermVec.q] using hs
  let k3 := (SNum K).bShift.bShift.bShift
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 4 3 := ![#'0,#'1,#'2,k3]
  have eB : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4),#2] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![k3,#'2] := by
    funext j; fin_cases j <;> simp [v]
  have eS : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 4)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![#'1] := by
    funext j; fin_cases j; simp [v]
  have eG : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 4),#0,#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![#'2,#'0,#'1] := by
    funext j; fin_cases j <;> simp [v]
  have eP : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![k3,#'0] := by
    funext j; fin_cases j <;> simp [v]
  have eQ : ((Bootstrapping.Semiterm.subst v)⨟ fun j => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4),#1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![k3,#'1] := by
    funext j; fin_cases j <;> simp [v]
  have hNum (w : Bootstrapping.Semiterm V ℒₒᵣ 3) :
      (SNum K).bShift.subst ![w] = k3 := by
    let vs : Bootstrapping.SemitermVec V ℒₒᵣ 1 3 := ![w]
    apply Bootstrapping.Semiterm.ext
    change termSubst ℒₒᵣ vs.val (termBShift ℒₒᵣ (successorNumeral K)) =
      termBShift ℒₒᵣ (termBShift ℒₒᵣ (termBShift ℒₒᵣ (successorNumeral K)))
    simp only [successorNumeral_termBShift,successorNumeral_termSubst K vs.isSemitermVec]
  have he : B.subst v = openConsequenceBody K (Internal.template vectorNamedProvability 0 K) := by
    simp only [B,zeroConsequenceBody,LCWQIsoGödelQuote.imply,quoteSubst,openConsequenceBody,
      vectorZero_open,Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_substs,
      eB,eS,eG,eP,eQ]
    simp [hNum]
    rfl
  change 𝓣open ⊢ ∀' ∀' ∀' (B.subst v) at ht
  simpa only [openConsequence,he] using ht

end
end PropSnd.NumeralRule.PositiveHistory
