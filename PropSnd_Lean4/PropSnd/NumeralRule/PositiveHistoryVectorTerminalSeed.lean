import PropSnd.NumeralRule.PositiveHistoryVectorTerminalReject
import PropSnd.NumeralRule.NativeInRangeCertificate
import PropSnd.NumeralRule.PositiveHistoryInitGuard

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.Definability NativeAbstraction NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance vectorTerminalSeedDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option maxHeartbeats 2500000
set_option maxRecDepth 4200
set_option quotPrecheck false in
local notation "𝓣term" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev R := vectorTerminalReject.val

private def checkedPacked : 𝚺₁.Semisentence 4 :=
  .mkSigma “q K w m. ∃ t, !pairDef t w m ∧ !pairDef q K t”

private theorem checkedPacked_read (v : Fin 4 → V) :
    Semiformula.Evalbm V v checkedPacked.val ↔ v 0 = ⟪v 1,⟪v 2,v 3⟫⟫ := by
  simp [checkedPacked]

open private slotReplace witnessEq from PropSnd.NumeralRule.NativeFixedNormalizeInstance in
private theorem sigma_successor_native {n : ℕ} (φ : Semisentence ℒₒᵣ n)
    (hφ : Hierarchy 𝚺 1 φ) (v : Fin n → V) (h : Semiformula.Evalbm V v φ) :
    𝓣term ⊢ (⌜φ⌝ : F V n).subst (fun i => SNum (v i)) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  let E : ℕ → Bootstrapping.SemitermVec V ℒₒᵣ n 0 :=
    fun k i => if i.val < k then SNum (v i) else 𝕹 (v i)
  have H (k : ℕ) (hk : k≤n) : 𝓣term ⊢ (⌜φ⌝ : F V n).subst (E k) := by
    induction k with
    | zero => simpa [E,toNumVec] using bold_sigma_one_complete (𝗣𝗔 : ArithmeticTheory) hφ h
    | succ k ih =>
      let j : Fin n := ⟨k,by omega⟩
      have bef : (fun i => if i=j then 𝕹 (v j) else E k i) = E k := by
        funext i
        by_cases hi : i=j
        · subst i; simp [E,j]
        · simp [hi]
      have aft : (fun i => if i=j then SNum (v j) else E k i) = E (k+1) := by
        funext i
        by_cases hi : i=j
        · subst i; simp [E,j]
        · have hh : i.val ≠ k := fun e => hi (Fin.ext e)
          have le : i.val < k+1 ↔ i.val < k := by omega
          simp [hi,E,le]
      rw [←aft]
      apply slotReplace (⌜φ⌝ : F V n) j (E k) _ _ (witnessEq (v j))
      rw [bef]
      exact ih (by omega)
  simpa [E,Fin.isLt] using H n le_rfl

private def terminalRejectTarget : Semisentence ℒₒᵣ 3 :=
  normalFormula (Internal.terminal vectorNamedProvability)

private def terminalRejectStd : Sentence ℒₒᵣ :=
  “∀ q K w m, !checkedPacked.val q K w m →
    (∀ d, !(normalFormula R) d q) → ¬!terminalRejectTarget K w m”

private theorem terminalRejectStd_PA : (𝗣𝗔 : ArithmeticTheory) ⊢ terminalRejectStd := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] terminalRejectStd
  simp [terminalRejectStd]
  intro q K w m Hpack Hall Hterm
  have ePack : (fun i => FirstOrder.Semiterm.val (standardModel M) ![m,w,K,q] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4), #2,#1,#0] i)) = ![q,K,w,m] := by
    funext i; fin_cases i <;> rfl
  have eR (d : M) : (fun i => FirstOrder.Semiterm.val (standardModel M) ![d,m,w,K,q] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 5), #4] i)) = ![d,q] := by
    funext i; fin_cases i <;> rfl
  have eT : (fun i => FirstOrder.Semiterm.val (standardModel M) ![m,w,K,q] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 4), #1,#0] i)) = ![K,w,m] := by
    funext i; fin_cases i <;> rfl
  rw [ePack,checkedPacked_read] at Hpack
  have e : q = ⟪K,⟪w,m⟫⟫ := Hpack
  have hAll (d : M) : Semiformula.Evalbm M ![d,⟪K,⟪w,m⟫⟫] R := by
    have h := Hall d
    rw [eR,e] at h
    exact (normalFormula_eval _ _).mp h
  rw [eT] at Hterm
  exact (vectorTerminalReject_all K w m).mp hAll ((normalFormula_eval _ _).mp Hterm)

noncomputable def terminalRejectMatrix (q : V) : V := qf 3 ![variableTerm 0,num q] R

theorem terminalRejectMatrix_only (q : V) : Only 0 (terminalRejectMatrix q) := by
  intro x r hx
  unfold terminalRejectMatrix
  apply replace_qf_fixed
  intro j
  match j with | ⟨0,_⟩ | ⟨1,_⟩ => simp [sub_variableTerm,Ne.symm hx]

open private bname_ne from PropSnd.Witness.Generator in
theorem terminalRejectMatrix_instance (q d : V) :
    replace 0 (num d) (terminalRejectMatrix q) = qf 3 ![num d,num q] R := by
  unfold terminalRejectMatrix
  rw [replace_qf_slot 3 (fun m => by simpa using bname_ne (V:=V) 0 (by decide) m)]
  congr 1
  funext j
  fin_cases j <;> simp

private theorem terminalRejectMatrix_native (q : V) :
    encodeFormula (allQ 0 (terminalRejectMatrix q)) =
    ((⌜∀' normalFormula R⌝ : F V 1).subst ![SNum q]).val := by
  have e := encode_qf_captured (V:=V) 3 R ![variableTerm 0,num q] [0]
    (Bootstrapping.SemitermVec.q (L:=ℒₒᵣ) (![SNum q] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0))
    (by intro i; fin_cases i
        · exact Or.inr ⟨0,by simp [bname],rfl⟩
        · exact Or.inl ⟨q,rfl⟩)
    (by intro i; fin_cases i
        · simp [capTerm,Bootstrapping.Semiterm.bvar]
        · change termBShift ℒₒᵣ (SNum q).val = capTerm 0 [0] (encodeTerm (num q))
          simp [encode_numeral,SNum])
  change abstractFree 0 0 (encodeFormula (terminalRejectMatrix q)) = _ at e
  have e' : encodeFormula (allQ 0 (terminalRejectMatrix q)) =
      qqAll (abstractFree 0 0 (encodeFormula (terminalRejectMatrix q))) := by
    simp [encodeFormula,formulaPair_allQ]
  rw [e',e]
  simp

open private trueSigmaPair from PropSnd.NumeralRule.NativeInRangeCertificate
open private numQuote from PropSnd.NumeralRule.Interpretation
open private bname_ne from PropSnd.Witness.Generator

private theorem terminalStdShape :
    (⌜terminalRejectStd⌝ : F V 0) = ∀' ∀' ∀' ∀'
      (((⌜checkedPacked.val⌝ : F V 4).subst ![#'3,#'2,#'1,#'0]) ➝
        (((⌜∀' normalFormula R⌝ : F V 1).subst ![#'3]) ➝
          ∼((⌜terminalRejectTarget⌝ : F V 3).subst ![#'2,#'1,#'0]))) := by
  simp [terminalRejectStd,Sentence.typed_quote_def,Rewriting.emb_subst_eq_subst_emb,
    Bootstrapping.Semiformula.substs_all,Bootstrapping.SemitermVec.q]
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> (funext i; fin_cases i <;> rfl)

theorem vector_terminal_reject_ordinary (K w m : V) :
    VBase K (imp (allQ 0 (terminalRejectMatrix ⟪K,⟪w,m⟫⟫))
        (Code.neg (qf 3 ![num K,num w,num m] (Internal.terminal vectorNamedProvability)))) := by
  let q := ⟪K,⟪w,m⟫⟫
  let a := allQ 0 (terminalRejectMatrix q)
  let t := qf 3 ![num K,num w,num m] (Internal.terminal vectorNamedProvability)
  have hs : Hierarchy 𝚺 1 checkedPacked.val := by
    cases checkedPacked with | mkSigma _ h => exact h
  have hd : 𝓣term ⊢ (⌜checkedPacked.val⌝ : F V 4).subst ![SNum q,SNum K,SNum w,SNum m] := by
    have H := sigma_successor_native checkedPacked.val hs ![q,K,w,m]
      ((checkedPacked_read ![q,K,w,m]).mpr rfl)
    have eq : (fun i => SNum (![q,K,w,m] i)) = ![SNum q,SNum K,SNum w,SNum m] := by
      funext i; fin_cases i <;> rfl
    simpa only [eq] using H
  have hPA : 𝓣term ⊢ (⌜terminalRejectStd⌝ : F V 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜terminalRejectStd_PA.get⌝,proof_of_quote_proof _⟩
  rw [terminalStdShape] at hPA
  let A := (⌜∀' normalFormula R⌝ : F V 1).subst ![SNum q]
  let B := (⌜terminalRejectTarget⌝ : F V 3).subst ![SNum K,SNum w,SNum m]
  have H : 𝓣term ⊢ A ➝ ∼B := by
    have h := TProof.specialize₄! hPA (SNum m) (SNum w) (SNum K) (SNum q)
    exact (by simpa [A,B,Bootstrapping.Semiformula.substs_substs] using h :
      𝓣term ⊢ ((⌜checkedPacked.val⌝ : F V 4).subst ![SNum q,SNum K,SNum w,SNum m]) ➝ (A ➝ ∼B)) ⨀ hd
  have na : encodeFormula a = A.val := terminalRejectMatrix_native q
  have nb : encodeFormula t = B.val := by
    have h := encode_qf_successor 3 ![K,w,m] (Internal.terminal vectorNamedProvability)
    have e : (fun i => num (![K,w,m] i)) = ![num K,num w,num m] := by
      funext i; fin_cases i <;> rfl
    rw [e] at h
    exact h
  have en : encodeFormula (Code.neg t) = Bootstrapping.neg ℒₒᵣ (encodeFormula t) := by
    rw [←(encode_signed t).2.2]
    simp [encodeFormula,encodeComplement,formulaPair_neg]
  have E : encodeFormula (Code.imp a (Code.neg t)) = (A ➝ ∼B).val := by
    rw [encode_imp,(encode_signed a).2.2,na,en,nb]
    rfl
  have h := (tprovable_iff_provable (T:=(𝗣𝗔 : ArithmeticTheory))).mp H
  apply (vector_base_iff _ _).mpr
  change FinitePAProof.Provable _ (encodeFormula (Code.imp a (Code.neg t)))
  rw [E]
  obtain ⟨d,hd⟩ := h
  exact ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩

theorem vector_terminal_rankOne_exact {T : V → Prop} (cl : Clauses T) (K w m : V)
    (H : VBase K (imp (allQ 0 (terminalRejectMatrix ⟪K,⟪w,m⟫⟫))
        (Code.neg (qf 3 ![num K,num w,num m] (Internal.terminal vectorNamedProvability))))) :
    let term := qf 3 ![num K,num w,num m] (Internal.terminal vectorNamedProvability)
    ¬T term → T (Internal.atCode vectorNamedProvability 1 K (Code.neg term)) := by
  dsimp only
  intro bad
  let q := ⟪K,⟪w,m⟫⟫
  let M := terminalRejectMatrix q
  let t := qf 3 ![num K,num w,num m] (Internal.terminal vectorNamedProvability)
  let b := vectorNamedProvability
  have e : (fun i => num (![K,w,m] i)) = ![num K,num w,num m] := by
    funext i; fin_cases i <;> rfl
  have ht := numQuote cl ![K,w,m] (Internal.terminal b)
  rw [e] at ht
  have hAll := (vectorTerminalReject_all K w m).mpr (fun h => bad (ht.mpr h))
  have hM : Sent (allQ 0 M) := sent_all (terminalRejectMatrix_only q)
  have htS : Sent t := sent_qf 3 (fun j => by fin_cases j <;> exact num_closed _) _
  have one := (Internal.truth_atCode_succ cl b 0 K (Code.neg t)).mpr (Or.inr
    ⟨sentNeg _ htS,M,hM,?_ ,H⟩)
  · simpa only [zero_add] using one
  · intro d
    have hSigma : Hierarchy 𝚺 1 R := vectorTerminalReject.sigma_prop
    obtain ⟨p,hp⟩ := trueSigmaPair hSigma d q (hAll d)
    have hc : VBase K (replace 0 (num d) M) := by
      change VBase K (replace 0 (num d) (terminalRejectMatrix q))
      rw [terminalRejectMatrix_instance]
      exact (vector_base_iff _ _).mpr ⟨p,FinitePAProof.native_PA_proof_in_extension hp⟩
    have hh := (Internal.truth_atCode_standard cl b 0 K (replace 0 (num d) M)).mpr
      ⟨sentInstance hM d,hc⟩
    simpa only [Nat.cast_zero] using hh

theorem vector_terminal_negative_lift {T : V → Prop} (cl : Clauses T) (K w m : V) :
    let term := qf 3 ![num K,num w,num m] (Internal.terminal vectorNamedProvability)
    ¬T term → T (Internal.atCode vectorNamedProvability 1 K (Code.neg term)) :=
  vector_terminal_rankOne_exact cl K w m (vector_terminal_reject_ordinary K w m)

end
end PropSnd.NumeralRule.PositiveHistory
