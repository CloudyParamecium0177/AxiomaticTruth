import PropSnd.NumeralRule.WitnessTupleActualPrepend
import PropSnd.NumeralRule.WitnessTupleTypedLink

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.NativeAbstraction
open PropSnd.NumeralRule.NativeFixedNormalize PropSnd.NumeralRule.WitnessVectorBase
open PropSnd.NumeralRule.FoundationFreeNames
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1100000
local instance paTupleClosing : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

open private cap_ex encode_and encode_ex encode_eqn from PropSnd.NumeralRule.NativeFixedFormulaQuote
open private oneMatrix oneMatrix_ex oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₒᵣ)

theorem encode_actual_tupleLink {t tail : V} (ht : t≠0) (hT : Only t tail) :
    encodeFormula (exQ 0 (tupleMatrix t tail)) = (tupleLink (oneMatrix t tail)).val := by
  let M := oneMatrix t tail
  have hM := oneMatrix_closed hT
  have hs : shift ℒₒᵣ M.val = M.val := congrArg (fun x : F V 1 => x.val) hM
  have hcTail : capFormula 0 [t,0] (encodeFormula tail) = (M.subst ![(#'0 : Bootstrapping.Semiterm V ℒₒᵣ 2)]).val := by
    have hRaw : substs1 ℒₒᵣ (^#0) M.val =
        (M.subst ![(#'0 : Bootstrapping.Semiterm V ℒₒᵣ 2)]).val := by
      simp [Bootstrapping.Semiterm.bvar, Bootstrapping.substs1]
    simp only [capFormula,zero_add]
    change abstractFree 1 0 M.val = _
    rw [abstractFree_of_flag M.isSemiformula.isUFormula 0 1 (flag_zero_of_shift_eq M.isSemiformula.isUFormula hs)]
    have hM1 := M.isSemiformula
    rw [Nat.cast_one] at hM1
    have h : subst ℒₒᵣ (^#0 ∷ 0) M.val = M.val :=
      Bootstrapping.subst_eq_self hM1 (by simp) (by simp)
    rw [←hRaw]
    exact h.symm
  show encodeFormula (exQ 0 (tupleMatrix t tail)) = (tupleLink M).val
  unfold tupleMatrix
  rw [encode_ex]
  change qqEx (capFormula 0 [0] (encodeFormula (exQ t (Code.and _ _)))) = _
  rw [cap_ex,encode_and,capFormula_and _ (encode_signed _).1 (encode_signed _).1,encode_eqn,
    capFormula_eq _ (encodeTerm_arity _ _) (encodeTerm_arity _ _)]
  simp only [encode_variableTerm,hcTail,capTerm,absTerm_fvar,Ne.symm ht,if_true,if_false,absTerm_bvar,zero_add]
  simp [tupleLink,tupleLinkBody,Bootstrapping.Semiterm.bvar]

theorem vector_tuple_link {k t tail : V} (ht : t≠0) (hT : Only t tail)
    (hP : VBase k (exQ t tail)) : VBase k (exQ 0 (tupleMatrix t tail)) := by
  let M := oneMatrix t tail
  have hM := oneMatrix_closed hT
  have hOut := encode_actual_tupleLink ht hT
  have hI := (tprovable_iff_provable (T:=(𝗣𝗔 : ArithmeticTheory))).mp (typed_tuple_link hM)
  rw [vector_base_iff,oneMatrix_ex] at hP
  rw [vector_base_iff,hOut]
  obtain ⟨d,hd⟩ := (FinitePAProof.provable_empty _).mpr hI
  let K := encodePremises (vectorToSeq k)
  have hD : FinitePAProof.Proof K d _ :=
    ⟨hd.1,FinitePAProof.derivation_extend (fun _ h => (FinitePAProof.not_listed_empty _ h).elim) hd.2⟩
  obtain ⟨e,de⟩ := hP
  exact ⟨_,FinitePAProof.mpProofCode_ok ((∃' M : F V 0).isSemiformula)
    (tupleLink M).isSemiformula hD de⟩

/-- The terminal uses the genuine variable-0 matrix required by the original
rule. This result does not settle ill-length rejection or the row projections. -/
theorem signed_tuple_terminal_fresh (k z bound out : V) (hout : Sent out) :
    let s := scanSteps k ⟪z,0⟫ (bound+1)
    let r := existentialRoster z (bound+1)
    ∃ t u y σ,
      2<t ∧ t<u ∧ u<y ∧ bound+1≤y ∧ TupleFold r t u y (len r) σ ∧
      let W := tupleMatrix t (π₁ (nth σ (len r)))
      Sent (allQ 0 W) ∧ VBase (π₁ s) (imp (allQ 0 (imp W out)) out) := by
  obtain ⟨t,u,y,σ,ht,htu,huy,hyb,hF,hS,hP⟩ := signed_tuple_existence_fresh k z bound
  refine ⟨t,u,y,σ,ht,htu,huy,hyb,hF,sent_all (tupleMatrix_only hS),?_⟩
  exact vector_exists_terminal hout
    (vector_tuple_link ((zero_le (2:V)).trans_lt ht).ne.symm hS hP)

theorem signed_tuple_terminal (k z bound out : V) (hout : Sent out) :
    let s := scanSteps k ⟪z,0⟫ (bound+1)
    let r := existentialRoster z (bound+1)
    ∃ t u y σ,
      2<t ∧ TupleFold r t u y (len r) σ ∧
      let W := tupleMatrix t (π₁ (nth σ (len r)))
      Sent (allQ 0 W) ∧ VBase (π₁ s) (imp (allQ 0 (imp W out)) out) := by
  obtain ⟨t,u,y,σ,ht,_,_,_,hF,hS,hP⟩ := signed_tuple_terminal_fresh k z bound out hout
  exact ⟨t,u,y,σ,ht,hF,hS,hP⟩

end
end PropSnd.NumeralRule.WitnessTable
