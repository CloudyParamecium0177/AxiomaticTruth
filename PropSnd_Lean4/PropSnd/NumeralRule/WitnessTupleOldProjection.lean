import PropSnd.NumeralRule.WitnessTupleActualPrepend
import PropSnd.NumeralRule.WitnessTupleTypedProjection
import PropSnd.NumeralRule.WitnessTupleGraphProjection

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.NativeAbstraction
open PropSnd.NumeralRule.NativeFixedNormalize PropSnd.NumeralRule.WitnessVectorBase
open PropSnd.Definability
open Entailment
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1600000
local instance paTupleOldProjection : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) := Bootstrapping.Semiformula V ℒₒᵣ n
open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend
open private tupleBody tupleEx from PropSnd.NumeralRule.WitnessTupleTypedPrepend
open private encode_ex from PropSnd.NumeralRule.NativeFixedFormulaQuote

open private only_ex_body from PropSnd.NumeralRule.WitnessTupleAssembler
open private tupleGraphStd from PropSnd.NumeralRule.WitnessTupleGraphNative

private theorem native_typed_mp {K : V} {P Q : F V 0} (h : 𝓣 ⊢ P ➝ Q) :
    FinitePAProof.Provable K P.val → FinitePAProof.Provable K Q.val := by
  intro hP
  obtain ⟨d,hd⟩ := (FinitePAProof.provable_empty _).mpr ((tprovable_iff_provable (T:=(𝗣𝗔:ArithmeticTheory))).mp h)
  have hD : FinitePAProof.Proof K d (P ➝ Q).val :=
    ⟨hd.1,FinitePAProof.derivation_extend (fun _ h => (FinitePAProof.not_listed_empty _ h).elim) hd.2⟩
  obtain ⟨e,he⟩ := hP
  exact ⟨_,FinitePAProof.mpProofCode_ok P.isSemiformula Q.isSemiformula hD he⟩

private theorem succNum_shift (a : V) : (SNum a).shift=SNum a := by
  apply Bootstrapping.Semiterm.ext
  exact successorNumeral_termShift a

private theorem tupleGraph_shift : (tupleGraphNative (V:=V)).shift=tupleGraphNative := by
  let Fstd : SyntacticSemiformula ℒₒᵣ 3 := Rewriting.emb tupleGraphStd
  change (⌜Fstd⌝ : F V 3).shift = ⌜Fstd⌝
  rw [←FirstOrder.Semiformula.typed_quote_shift (V:=V) Fstd]
  have hEmb : Rewriting.shift Fstd = Fstd := by
    unfold Fstd Rewriting.shift Rewriting.emb
    rw [←TransitiveRewriting.comp_app]
    congr 2
    ext x <;> simp
  rw [hEmb]

theorem encode_tuplePrepend_numeral {t u y p tail : V}
    (ht : 2<t) (hu : 2<u) (hy : 2<y)
    (htu : t≠u) (hty : t≠y) (huy : u≠y)
    (hFresh : p<y) (hp : Sent p) (he : (exTagP .arg).eval p=1)
    (hT : Only u tail) (w : V) :
    encodeFormula (replace t (num w) (tuplePrepend t u y p tail)) =
      ((∃' ∃' (tupleBody (oneMatrix u tail)
        (oneMatrix ((exNameP .arg).eval p) ((exMatrixP .arg).eval p))
        (tupleGraphNative (V:=V))).subst ![#'0,#'1,(SNum w).bShift.bShift]) : F V 0).val := by
  rw [←instantiate_encodeFormula]
  have H := encode_actual_tuplePrepend ht hu hy htu hty huy hFresh hp he hT
  rw [encode_ex] at H
  change qqEx (abstractFree 0 t (encodeFormula (tuplePrepend t u y p tail))) = qqEx _ at H
  rw [qqEx_inj] at H
  rw [H]
  change ((∃' ∃' _ : F V 1).subst ![SNum w]).val = _
  simp [Bootstrapping.SemitermVec.q]

theorem vector_tuplePrepend_project {k t u y p tail w a b : V}
    (ht : 2<t) (hu : 2<u) (hy : 2<y)
    (htu : t≠u) (hty : t≠y) (huy : u≠y)
    (hFresh : p<y) (hp : Sent p) (he : (exTagP .arg).eval p=1)
    (hT : Only u tail) (hW : w=(a ∷ b))
    (h : VBase k (replace t (num w) (tuplePrepend t u y p tail))) :
    VBase k (replace u (num b) tail) ∧ VBase k (rowInstance p a) := by
  classical
  let x := (exNameP .arg).eval p
  let d := (exMatrixP .arg).eval p
  let M := oneMatrix u tail
  let N := oneMatrix x d
  have hx : Sent (exQ x d) := exTagP_sound he ▸ hp
  have hM : M.shift=M := oneMatrix_closed hT
  have hN : N.shift=N := oneMatrix_closed (only_ex_body hx)
  have proj := typed_tuple_projection hM hN tupleGraph_shift (succNum_shift w)
    (succNum_shift a) (succNum_shift b) (exact_graph_successor_discharge w a b hW)
  have h₁ := C!_trans proj and₁!
  have h₂ := C!_trans proj and₂!
  rw [vector_base_iff,encode_tuplePrepend_numeral ht hu hy htu hty huy hFresh hp he hT w] at h
  constructor
  · rw [vector_base_iff,←instantiate_encodeFormula]
    exact native_typed_mp h₁ h
  · rw [vector_base_iff,rowInstance,←instantiate_encodeFormula]
    exact native_typed_mp h₂ h

open private cap_ex encode_and encode_eqn from PropSnd.NumeralRule.NativeFixedFormulaQuote
open private slotReplace witnessEq from PropSnd.NumeralRule.NativeFixedNormalizeInstance

theorem vector_tupleLink_project {k t tail w : V}
    (ht : t≠0) (hT : Only t tail)
    (h : VBase k (replace 0 (num w) (tupleMatrix t tail))) :
    VBase k (replace t (num w) tail) := by
  let M := oneMatrix t tail
  have hM : M.shift=M := oneMatrix_closed hT
  have hm := typed_tuple_link_project hM (succNum_shift w)
  have hCode : encodeFormula (replace 0 (num w) (tupleMatrix t tail)) =
      ((∃' ((#'0 ≐ (SNum w).bShift) ⋏ M)) : F V 0).val := by
    rw [tupleMatrix_instance ht hT w,encode_ex]
    change qqEx (capFormula 0 [t] (encodeFormula (Code.and _ _))) = _
    rw [encode_and,capFormula_and _ (encode_signed _).1 (encode_signed _).1,encode_eqn,
      capFormula_eq _ (encodeTerm_arity _ _) (encodeTerm_arity _ _),encode_variableTerm,encode_numeral]
    simp [capTerm,capFormula,M,oneMatrix,SNum,successorNumeral_termBShift,abstraction_successorNumeral]
  rw [vector_base_iff,hCode] at h
  rw [vector_base_iff,←instantiate_encodeFormula]
  exact native_typed_mp hm h

theorem vector_tupleZero_impossible {k t w out : V} (hw : w≠0)
    (h : VBase k (replace t (num w) (tupleZero t))) : VBase k out := by
  classical
  let zer := SNum (0:V)
  have hz : zer = 𝕹 (0:V) := by
    apply Bootstrapping.Semiterm.ext
    simp [zer,SNum,successorNumeral_zero]
  let A : F V 1 := (#'0 ≉ zer.bShift)
  have hd : 𝓣 ⊢ A.subst ![𝕹 w] := by
    simpa [A,hz] using numeral_ne (𝗣𝗔 : ArithmeticTheory) hw
  have hneq : 𝓣 ⊢ (SNum w) ≉ zer := by
    have H := slotReplace A 0 ![𝕹 w] _ _ (witnessEq w)
    have e (t : Bootstrapping.Term V ℒₒᵣ) : (fun j : Fin 1 => if j=0 then t else (𝕹 w)) = ![t] := by
      funext j
      fin_cases j
      rfl
    simpa [e,A] using H (by simpa [e] using hd)
  let Q : F V 0 := ⟨encodeFormula out,(encode_signed out).1⟩
  have hn : 𝓣 ⊢ ∼((SNum w) ≐ zer) := by simpa using hneq
  have hh : 𝓣 ⊢ ∼((SNum w) ≐ zer) ➝ ((SNum w) ≐ zer) ➝ Q := CNC!
  have hf : 𝓣 ⊢ ((SNum w) ≐ zer) ➝ Q := hh ⨀ hn
  have he : encodeFormula (replace t (num w) (tupleZero t)) = ((SNum w) ≐ zer).val := by
    simp [tupleZero,encode_eqn,encode_numeral,encode_zero,zer,SNum,successorNumeral_zero,nativeZero_eq]
  rw [vector_base_iff,he] at h
  rw [vector_base_iff]
  exact native_typed_mp hf h

theorem vector_tuplePrepend_zero_impossible {k t u y p tail out : V}
    (ht : 2<t) (hu : 2<u) (hy : 2<y)
    (htu : t≠u) (hty : t≠y) (huy : u≠y)
    (hFresh : p<y) (hp : Sent p) (he : (exTagP .arg).eval p=1)
    (hT : Only u tail)
    (h : VBase k (replace t (num 0) (tuplePrepend t u y p tail))) : VBase k out := by
  classical
  let x := (exNameP .arg).eval p
  let d := (exMatrixP .arg).eval p
  let M := oneMatrix u tail
  let N := oneMatrix x d
  have hx : Sent (exQ x d) := exTagP_sound he ▸ hp
  have hM : M.shift=M := oneMatrix_closed hT
  have hN : N.shift=N := oneMatrix_closed (only_ex_body hx)
  have proj := typed_tuple_graph_empty hM hN tupleGraph_shift (succNum_shift (0:V)) (exact_graph_zero (V:=V))
  let Q : F V 0 := ⟨encodeFormula out,(encode_signed out).1⟩
  have hQ : 𝓣 ⊢ (⊥ : F V 0) ➝ Q := efq!
  rw [vector_base_iff,encode_tuplePrepend_numeral ht hu hy htu hty huy hFresh hp he hT 0] at h
  rw [vector_base_iff]
  exact native_typed_mp (C!_trans proj hQ) h

end
end PropSnd.NumeralRule.WitnessTable
