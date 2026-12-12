import PropSnd.NumeralRule.WitnessTupleReabstract
import PropSnd.NumeralRule.WitnessTupleGraphNative
import PropSnd.NumeralRule.WitnessTupleTypedPrepend
import PropSnd.NumeralRule.WitnessTupleProofFold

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
set_option maxHeartbeats 1600000
local instance paTupleActualPrepend : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

open private cap_ex encode_and encode_ex from PropSnd.NumeralRule.NativeFixedFormulaQuote
open private only_ex_body from PropSnd.NumeralRule.WitnessTupleAssembler
open private tupleEx tupleBody from PropSnd.NumeralRule.WitnessTupleTypedPrepend
open private tupleGraphStd from PropSnd.NumeralRule.WitnessTupleGraphNative

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₒᵣ)

private def oneMatrix (u tail : V) : F V 1 :=
  ⟨abstractFree 0 u (encodeFormula tail), by
    simpa using abstractFree_arity u (encode_signed tail).1⟩

private theorem oneMatrix_ex (u tail : V) :
    encodeFormula (exQ u tail) = ((∃' oneMatrix u tail) : F V 0).val :=
  encode_ex u tail

private theorem oneMatrix_closed {u tail : V} (h : Only u tail) :
    (oneMatrix u tail).shift = oneMatrix u tail := by
  have hs := encodeFormula_closed_shift (sent_ex h)
  rw [oneMatrix_ex] at hs
  change shift ℒₒᵣ (qqEx (oneMatrix u tail).val) = qqEx (oneMatrix u tail).val at hs
  rw [shift_ex (oneMatrix u tail).isSemiformula.isUFormula,qqEx_inj] at hs
  apply Bootstrapping.Semiformula.ext
  change Bootstrapping.shift ℒₒᵣ (oneMatrix u tail).val = _
  exact hs

theorem encode_actual_tuplePrepend {t u y p tail : V}
    (ht : 2<t) (hu : 2<u) (hy : 2<y)
    (htu : t≠u) (hty : t≠y) (huy : u≠y)
    (hFresh : p<y) (hp : Sent p) (he : (exTagP .arg).eval p=1)
    (hT : Only u tail) :
    encodeFormula (exQ t (tuplePrepend t u y p tail)) =
      (tupleEx (oneMatrix u tail)
        (oneMatrix ((exNameP .arg).eval p) ((exMatrixP .arg).eval p))
        (tupleGraphNative (V:=V))).val := by
  let x := (exNameP .arg).eval p
  let b := (exMatrixP .arg).eval p
  let q := replace x (variableTerm y) b
  have hOld : p = exQ x b := exTagP_sound he
  have hb : Sent (exQ x b) := hOld ▸ hp
  let M := oneMatrix u tail
  let N := oneMatrix x b
  let G : F V 3 := tupleGraphNative
  have hM : M.shift=M := oneMatrix_closed hT
  have hN : N.shift=N := oneMatrix_closed (only_ex_body hb)
  let Xm : F V 3 := M.subst ![#'1]
  let Xn : F V 3 := N.subst ![#'0]
  have hXm : Xm.shift=Xm := by simp [Xm,Bootstrapping.Semiformula.shift_substs,hM]
  have hXn : Xn.shift=Xn := by simp [Xn,Bootstrapping.Semiformula.shift_substs,hN]
  have hXms : shift ℒₒᵣ Xm.val = Xm.val :=
    congrArg (fun x : F V 3 => x.val) hXm
  have hXns : shift ℒₒᵣ Xn.val = Xn.val :=
    congrArg (fun x : F V 3 => x.val) hXn
  have qFresh : b ≤ y := (ex_parts_lt x b).2.le.trans (hOld ▸ hFresh.le)
  have hcTail : capFormula 0 [y,u,t] (encodeFormula tail) = Xm.val := by
    simp only [capFormula,zero_add,one_add_one_eq_two]
    rw [abstractFree_of_old_absent (hT y (num 0) huy.symm),abstractFree_at_bound_slot]
    have hRaw : substs1 ℒₒᵣ (^#1) (abstractFree 0 u (encodeFormula tail)) = Xm.val := by
      simp [Xm, M, oneMatrix, Bootstrapping.Semiterm.bvar, Bootstrapping.substs1]
    rw [hRaw]
    exact abstractFree_of_flag Xm.isSemiformula.isUFormula t 2
      (flag_zero_of_shift_eq Xm.isSemiformula.isUFormula hXms)
  have hcQ : capFormula 0 [y,u,t] (encodeFormula q) = Xn.val := by
    have e := abstractFree_of_fresh_named_open qFresh hb
    have e' : abstractFree 0 y (encodeFormula q) = Xn.val := by
      rw [e]
      have hN1 := N.isSemiformula
      rw [Nat.cast_one] at hN1
      have h : subst ℒₒᵣ (^#0 ∷ 0) N.val = N.val :=
        Bootstrapping.subst_eq_self hN1 (by simp) (by simp)
      simpa [Xn, Bootstrapping.Semiterm.bvar, N, oneMatrix] using h.symm
    simp only [capFormula,zero_add,one_add_one_eq_two]
    rw [e',abstractFree_of_flag Xn.isSemiformula.isUFormula u 1
      (flag_zero_of_shift_eq Xn.isSemiformula.isUFormula hXns)]
    exact abstractFree_of_flag Xn.isSemiformula.isUFormula t 2
      (flag_zero_of_shift_eq Xn.isSemiformula.isUFormula hXns)
  have hcG : capFormula 0 [y,u,t] (encodeFormula (prependGraph t y u)) =
      (G.subst ![#'(2:Fin 3),#'(0:Fin 3),#'(1:Fin 3)]).val := by
    apply prependGraph_cap_exact ht hy hu
    · simp [capTerm,hty,htu,one_add_one_eq_two]
    · simp [capTerm]
    · simp [capTerm,huy]
  show encodeFormula (exQ t (tuplePrepend t u y p tail)) = (tupleEx M N G).val
  unfold tuplePrepend
  rw [encode_ex]
  change qqEx (capFormula 0 [t] (encodeFormula (exQ u (exQ y (Code.and _ (Code.and _ _)))))) = _
  rw [cap_ex,cap_ex,encode_and,capFormula_and _ (encode_signed _).1 (encode_signed _).1,
    encode_and,capFormula_and _ (encode_signed _).1 (encode_signed _).1]
  change qqEx (qqEx (qqEx (qqAnd
    (capFormula 0 [y,u,t] (encodeFormula (prependGraph t y u)))
    (qqAnd (capFormula 0 [y,u,t] (encodeFormula tail)) (capFormula 0 [y,u,t] (encodeFormula q)))))) = _
  rw [hcG,hcTail,hcQ]
  rfl

theorem vector_actual_prepend {k t u y p tail : V}
    (ht : 2<t) (hu : 2<u) (hy : 2<y)
    (htu : t≠u) (hty : t≠y) (huy : u≠y)
    (hFresh : p<y) (hp : Sent p) (he : (exTagP .arg).eval p=1)
    (hT : Only u tail) (hP : VBase k p) (hTail : VBase k (exQ u tail)) :
    VBase k (exQ t (tuplePrepend t u y p tail)) := by
  let x := (exNameP .arg).eval p
  let b := (exMatrixP .arg).eval p
  have hOld : p = exQ x b := exTagP_sound he
  have hb : Sent (exQ x b) := hOld ▸ hp
  let M := oneMatrix u tail
  let N := oneMatrix x b
  let G : F V 3 := tupleGraphNative
  have hM : M.shift=M := oneMatrix_closed hT
  have hN : N.shift=N := oneMatrix_closed (only_ex_body hb)
  have hG : G.shift=G := by
    let Fstd : SyntacticSemiformula ℒₒᵣ 3 := Rewriting.emb tupleGraphStd
    change (⌜Fstd⌝ : F V 3).shift = ⌜Fstd⌝
    rw [←FirstOrder.Semiformula.typed_quote_shift (V:=V) Fstd]
    have hEmb : Rewriting.shift Fstd = Fstd := by
      unfold Fstd Rewriting.shift Rewriting.emb
      rw [←TransitiveRewriting.comp_app]
      congr 2
      ext x <;> simp
    rw [hEmb]
  have hOut : encodeFormula (exQ t (tuplePrepend t u y p tail)) = (tupleEx M N G).val :=
    encode_actual_tuplePrepend ht hu hy htu hty huy hFresh hp he hT
  have hTot : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ ∀' ∀' ∃' G := by
    apply (tprovable_iff_provable (T:=(𝗣𝗔 : ArithmeticTheory))).mpr
    have H := tuple_arithmetic_proof tupleGraphStd_total_PA (V:=V)
    have hQuote : (⌜(∀' ∀' ∃' tupleGraphStd : Sentence ℒₒᵣ)⌝ : V) =
        ((∀' ∀' ∃' G) : F V 0).val := by
      calc
        _ = (⌜(∀' ∀' ∃' tupleGraphStd : Sentence ℒₒᵣ)⌝ : F V 0).val :=
          FirstOrder.Sentence.quote_eq (∀' ∀' ∃' tupleGraphStd : Sentence ℒₒᵣ)
        _ = _ := congrArg (fun a : F V 0 => a.val) (by
          simp only [LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.ex]
          rfl)
    exact hQuote ▸ H
  have hI := typed_prepend hM hN hG hTot
  have hI' := (tprovable_iff_provable (T:=(𝗣𝗔 : ArithmeticTheory))).mp hI
  rw [vector_base_iff] at hP hTail ⊢
  rw [hOld,oneMatrix_ex] at hP
  rw [oneMatrix_ex] at hTail
  rw [hOut]
  obtain ⟨d,hd⟩ := (FinitePAProof.provable_empty _).mpr hI'
  let K := encodePremises (vectorToSeq k)
  have hD : FinitePAProof.Proof K d _ :=
    ⟨hd.1,FinitePAProof.derivation_extend (fun _ h => (FinitePAProof.not_listed_empty _ h).elim) hd.2⟩
  obtain ⟨e,de⟩ := hTail
  obtain ⟨f,df⟩ := hP
  have hOne := FinitePAProof.mpProofCode_ok ((∃' M : F V 0).isSemiformula)
    ((∃' N ➝ tupleEx M N G : F V 0).isSemiformula) hD de
  exact ⟨_,FinitePAProof.mpProofCode_ok ((∃' N : F V 0).isSemiformula)
    (tupleEx M N G).isSemiformula hOne df⟩

/-- End-to-end ordinary existence with the concrete signed Vec and arbitrary
internal number of its positive existential premises. -/
theorem signed_tuple_existence_fresh (k z bound : V) :
    let s := scanSteps k ⟪z,0⟫ (bound+1)
    let r := existentialRoster z (bound+1)
    ∃ t u y σ,
      2<t ∧ t<u ∧ u<y ∧ bound+1≤y ∧ (TupleFold r t u y (len r) σ) ∧
      Only t (π₁ (nth σ (len r))) ∧
      VBase (π₁ s) (exQ t (π₁ (nth σ (len r)))) := by
  dsimp only
  let s := scanSteps k ⟪z,0⟫ (bound+1)
  let r := existentialRoster z (bound+1)
  let t := bound+4
  let u := t+1
  let y := u+1
  obtain ⟨σ,hσ⟩ := tupleFold_ex r t u y (len r)
  have h24 : (2:V)<4 := by exact_mod_cast (by decide : (2:ℕ)<4)
  have ht : 2<t := h24.trans_le (le_add_self : 4≤bound+4)
  have htu : t<u := lt_add_one _
  have huy : u<y := lt_add_one _
  have hyb : bound+1≤y := by
    change bound+1≤((bound+4)+1)+1
    exact (add_le_add_left (by exact_mod_cast (by decide : (1:ℕ)≤4)) bound).trans
      ((le_self_add : bound+4≤(bound+4)+1).trans le_self_add)
  have hr (i : V) (hi : i < len r) :
      Sent (nth r i) ∧ (exTagP .arg).eval (nth r i) = 1 ∧
        nth r i < bound+1 ∧ (∃ j < len (π₁ s), nth (π₁ s) j = nth r i) := by
    obtain ⟨ha,hb,hc,hd,_⟩ := (roster_exact k z 0 (bound+1)).2.2 i hi
    exact ⟨ha,hb,hc,hd⟩
  have hScope := tupleFold_scope hσ (fun i hi => ⟨(hr i hi).1,(hr i hi).2.1⟩) le_rfl _ le_rfl
  have wf : Language.DefinableRel ℒₒᵣ (VBase (V:=V)) := by
    refine ⟨Rewriting.emb vectorNamedProvability,?_⟩
    intro v
    have he : (![v 0,v 1] : Fin 2 → V) = v := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact Fin.cases rfl (fun j => Fin.elim0 j) j
    rw [Semiformula.Evalm,Semiformula.eval_emb]
    change Semiformula.Evalbm V v vectorNamedProvability ↔
      Semiformula.Evalbm V ![v 0,v 1] vectorNamedProvability
    rw [he]
  letI := wf
  have hProof : ∀ j ≤ len r, VBase (π₁ s) (exQ t (π₁ (nth σ j))) ∧
      VBase (π₁ s) (exQ u (π₂ (nth σ j))) := by
    apply paInd
    · unfold exQ
      arith_def
    · intro _
      rw [hσ.2.1,pi₁_pair,pi₂_pair]
      exact ⟨vector_tuple_zero _ t,vector_tuple_zero _ u⟩
    · intro j ih hj
      have hlt : j < len r := lt_of_lt_of_le (lt_add_one j) hj
      have hpos : 0 < len r := (zero_le j).trans_lt hlt
      let i := len r-(j+1)
      have hi : i < len r := tsub_lt_self hpos ((zero_le j).trans_lt (lt_add_one j))
      obtain ⟨hSent,hTag,hB,v,hv,hLit⟩ := hr i hi
      obtain ⟨hT,hU⟩ := tupleFold_scope hσ (fun a ha => ⟨(hr a ha).1,(hr a ha).2.1⟩)
        le_rfl _ hlt.le
      obtain ⟨ihT,ihU⟩ := ih hlt.le
      have hP := vector_base_listed hv hLit
      rw [hσ.2.2 j hlt]
      simp only [tupleFoldStep,pi₁_pair,pi₂_pair]
      exact ⟨vector_actual_prepend ht (ht.trans htu) (ht.trans (htu.trans huy))
          htu.ne (htu.trans huy).ne huy.ne (hB.trans_le hyb) hSent hTag hU hP ihU,
        vector_actual_prepend (ht.trans htu) ht (ht.trans (htu.trans huy))
          htu.ne.symm huy.ne (htu.trans huy).ne (hB.trans_le hyb) hSent hTag hT hP ihT⟩
  exact ⟨t,u,y,σ,ht,htu,huy,hyb,hσ,hScope.1,(hProof _ le_rfl).1⟩

theorem signed_tuple_existence (k z bound : V) :
    let s := scanSteps k ⟪z,0⟫ (bound+1)
    let r := existentialRoster z (bound+1)
    ∃ t u y σ,
      2<t ∧ (TupleFold r t u y (len r) σ) ∧
      Only t (π₁ (nth σ (len r))) ∧
      VBase (π₁ s) (exQ t (π₁ (nth σ (len r)))) := by
  obtain ⟨t,u,y,σ,ht,_,_,_,hf,hs,hp⟩ := signed_tuple_existence_fresh k z bound
  exact ⟨t,u,y,σ,ht,hf,hs,hp⟩

end
end PropSnd.NumeralRule.WitnessTable
