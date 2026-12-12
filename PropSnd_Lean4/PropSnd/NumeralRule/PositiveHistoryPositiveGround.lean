import PropSnd.NumeralRule.PositiveHistoryPositiveMatrix
import PropSnd.NumeralRule.NativeLobFixedInstances
import PropSnd.NumeralRule.NativeRankOneTransport

/-! Ground actual guarded matrix instance, using a native proof of fixed
arithmetic functionality and generic native PA equality substitution. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.Definability NativeAbstraction NativeFixedNormalize NativeLobFixedInstances
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance positiveGroundDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne

private def instanceP : Program := Program.replace .zero (.num (.snd .arg)) (.fst .arg)
private def instanceSigma : 𝚺₁.Semisentence 3 :=
  .mkSigma “u m x. ∃ t, !pairDef t m x ∧ !instanceP.graph u t”
private theorem instanceSigma_exact : instanceSigma.val = instanceGraph := rfl

private abbrev I : Semisentence ℒₒᵣ 3 := normalFormula instanceGraph
private def instGuard (m x : V) : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
  (⌜I⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst
    ![Bootstrapping.Semiterm.bvar 0,(SNum m).bShift,(SNum x).bShift]

private def functionBody (F : Semisentence ℒₒᵣ 3) : Semisentence ℒₒᵣ 3 :=
  “x m d. !F d m x → ∀ u, !F u m x ↔ d = u”

private theorem functionPA : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' functionBody I := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' functionBody I)
  simp [functionBody,normalFormula_eval]
  intro d m x h u
  rw [h]
  exact eq_comm

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
private theorem functionSpecialize (F : Semisentence ℒₒᵣ 3)
    (h : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' functionBody F)
    (d m x : Bootstrapping.Term V ℒₒᵣ) :
    let N : Bootstrapping.Semiformula V ℒₒᵣ 3 := ⌜F⌝
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      N.subst ![d,m,x] ➝ ∀' ((N.subst ![Bootstrapping.Semiterm.bvar 0,m.bShift,x.bShift])
        ⭤ (d.bShift ≐ Bootstrapping.Semiterm.bvar 0)) := by
  have hh : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' ∀' ∀' functionBody F⌝ : Bootstrapping.Formula V ℒₒᵣ) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜h.get⌝,proof_of_quote_proof _⟩
  have ht : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ∀' ∀' ∀' (⌜functionBody F⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3) := by simpa using hh
  simpa [functionBody,quoteSubst,FirstOrder.Semiterm.empty_typed_quote_bvar,
    Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q,Matrix.comp_vecCons',
    Matrix.vecHead,Matrix.vecTail,Fin.succ] using TProof.specialize₃! ht x m d

private theorem instGround (m x : V) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜I⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst ![SNum (replace 0 (num x) m),SNum m,SNum x] := by
  have hs : Hierarchy 𝚺 1 instanceGraph := by
    rw [←instanceSigma_exact]
    cases instanceSigma with | mkSigma _ h => exact h
  apply sigmaIII hs
  simp

private theorem instGraphValue (m x : V) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (instGuard m x).subst ![SNum (replace 0 (num x) m)] := by
  simpa [instGuard,Bootstrapping.Semiformula.substs_substs]
    using instGround (V:=V) m x

private theorem instGraphFunctional (m x : V) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ∀' (instGuard m x ⭤ ((SNum (replace 0 (num x) m)).bShift ≐ Bootstrapping.Semiterm.bvar 0)) := by
  exact functionSpecialize I functionPA (SNum (replace 0 (num x) m)) (SNum m) (SNum x)
    ⨀! instGround m x

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
open private absOpenImp from PropSnd.NumeralRule.PositiveHistoryNegativeReabstract in
theorem positiveGround_native (m x P : V) (hp : Only 0 P) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula
      (imp (replace 0 (num (replace 0 (num x) m)) P)
        (replace 1 (num x) (positiveInstanceMatrix m P)))) := by
  let A := oneMatrix 0 P
  let G := instGuard m x
  let d := replace 0 (num x) m
  let t := SNum d
  have ht : t.shift = t := by
    apply Bootstrapping.Semiterm.ext
    simp [t,SNum]
  have H := NativeLobDiagonalCollapse.collapse G A t ht
    (instGraphValue m x) (instGraphFunctional m x)
  have h := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp (C_of_E_mpr! H)
  have eA : (A.subst ![t]).val = encodeFormula (replace 0 (num d) P) :=
    instantiate_encodeFormula 0 d P
  have eG : abstractFree 0 0 (encodeFormula (qf 3 ![variableTerm 0,num m,num x] instanceGraph)) = G.val := by
    change capFormula 0 [0] (encodeFormula (qf 3 ![variableTerm 0,num m,num x] instanceGraph)) = G.val
    apply encode_qf_captured
    · intro j
      fin_cases j
      · exact Or.inr ⟨0,by simp [bname],rfl⟩
      · exact Or.inl ⟨m,rfl⟩
      · exact Or.inl ⟨x,rfl⟩
    · intro j
      fin_cases j
      · simp [capTerm,Bootstrapping.Semiterm.bvar]
      · change termBShift ℒₒᵣ (SNum m).val = capTerm 0 [0] (encodeTerm (num m))
        simp [SNum,encode_numeral]
      · change termBShift ℒₒᵣ (SNum x).val = capTerm 0 [0] (encodeTerm (num x))
        simp [SNum,encode_numeral]
  have eB : encodeFormula (replace 1 (num x) (positiveInstanceMatrix m P)) =
      (∀' (G ➝ A) : Bootstrapping.Formula V ℒₒᵣ).val := by
    rw [positiveInstanceMatrix_instance hp]
    rw [show encodeFormula (allQ 0 (imp (qf 3 ![variableTerm 0,num m,num x] instanceGraph) P)) =
      qqAll (abstractFree 0 0 (encodeFormula (imp (qf 3 ![variableTerm 0,num m,num x] instanceGraph) P))) by
        simp [encodeFormula,formulaPair_allQ],absOpenImp,eG]
    rfl
  rw [encode_imp,(encode_signed _).2.2,←eA,eB]
  exact h

end
end PropSnd.NumeralRule.PositiveHistory
