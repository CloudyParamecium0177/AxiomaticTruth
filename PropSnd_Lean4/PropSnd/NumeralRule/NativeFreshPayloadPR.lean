import PropSnd.NumeralRule.NativeSealExistsTransportPR
import PropSnd.NumeralRule.NativeEqualityTransportBoolPR

namespace PropSnd.NumeralRule.NativeFreshTransport
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeOpen NativeShiftProgram FinitePAProof NativeEqualityTransportBoolPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (i : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ i

open private sourceSeqP sourceSeqP_exact targetP targetP_exact
  from PropSnd.NumeralRule.NativeSealExistsTransportPR

private def gP := Program.fst .arg
private def pP := Program.fst (.snd .arg)
private def qP := Program.fst (.snd (.snd .arg))
private def hP := Program.fst (.snd (.snd (.snd .arg)))
private def dP := Program.snd (.snd (.snd (.snd .arg)))
private def negP (p : Program) := Program.call nativeNegProgram p
private def andP (p q : Program) := Program.plus (.pair (.constant 4) (.pair p q)) .one

private def preservePayload (g p q h d : Program) : Program :=
  let H := negP (.call shiftFormulaP g)
  let a := Program.call freeP p
  let b := Program.call freeP q
  let c := Program.call freeP h
  let C := Program.ins H (.ins (negP c) (.ins c .zero))
  let dh := Program.plus (.pair C (.pair .zero c)) .one
  .call andTransportP
    (.pair H (.pair a (.pair c (.pair b (.pair c (.pair d dh))))))

/-- Input ⟪G,P,Q,H,d⟫, with d deriving {¬shift G, ¬free P, free Q}.
The *same matrix H* is retained literally in the two existential clauses. -/
def freshPayloadP : Program :=
  .call sealExistsTransportP
    (.pair gP (.pair (andP pP hP) (.pair (andP qP hP) (preservePayload gP pP qP hP dP))))

theorem freshPayloadP_primrec : Primrec (Native.run freshPayloadP) := Native.run_primrec _

attribute [local irreducible] sealExistsTransportP andTransportP freeP shiftFormulaP in
theorem freshPayloadP_checked (G : F V 0) (P Q H : F V 1) {d : V}
    (hd : PA.DerivationOf d
      (insert (∼G.shift).val (insert (∼P.free).val ({Q.free.val}:V)))) :
    PA.Proof (freshPayloadP.eval ⟪G.val,P.val,Q.val,H.val,d⟫)
      (G ➝ (∃' (P ⋏ H)) ➝ (∃' (Q ⋏ H))).val := by
  let g := (∼G.shift).val
  let p := P.free.val
  let q := Q.free.val
  let h := H.free.val
  let S : V := insert g (insert (neg ℒₒᵣ h) ({h}:V))
  let dh : V := axL S h
  have hg : IsFormula ℒₒᵣ g := (∼G.shift).isSemiformula
  have hp : IsFormula ℒₒᵣ p := P.free.isSemiformula
  have hq : IsFormula ℒₒᵣ q := Q.free.isSemiformula
  have hh : IsFormula ℒₒᵣ h := H.free.isSemiformula
  have Hh : PA.DerivationOf dh S :=
    ⟨by simp [dh],Theory.Derivation.axL (by simp [S,hg,hh]) (by simp [S]) (by simp [S])⟩
  let f := andTransportP.eval ⟪g,p,h,q,h,d,dh⟫
  have hf := andTransportP_checked hg hp hh hq hh hd Hh
  have eL : (P ⋏ H).free = P.free ⋏ H.free := by simp [Bootstrapping.Semiformula.free]
  have eR : (Q ⋏ H).free = Q.free ⋏ H.free := by simp [Bootstrapping.Semiformula.free]
  have hF : PA.DerivationOf f (insert (∼G.shift).val
      (insert (∼(P ⋏ H).free).val ({(Q ⋏ H).free.val}:V))) := by
    rw [eL,eR]
    exact hf
  let inp : V := ⟪G.val,P.val,Q.val,H.val,d⟫
  have ep : IsSemiformula ℒₒᵣ 1 P.val := by exact_mod_cast P.isSemiformula
  have eq : IsSemiformula ℒₒᵣ 1 Q.val := by exact_mod_cast Q.isSemiformula
  have eh : IsSemiformula ℒₒᵣ 1 H.val := by exact_mod_cast H.isSemiformula
  have es : shiftFormulaP.eval G.val = G.shift.val := shiftFormulaOut_exact G.val G.isSemiformula.isUFormula
  have en : nativeNegProgram.eval G.shift.val = g := nativeNegCode_exact G.shift.isSemiformula.isUFormula
  have efP : freeP.eval P.val = p := freeP_exact ep
  have efQ : freeP.eval Q.val = q := freeP_exact eq
  have efH : freeP.eval H.val = h := freeP_exact eh
  have enH : nativeNegProgram.eval h = neg ℒₒᵣ h := nativeNegCode_exact hh.isUFormula
  have ef : (preservePayload gP pP qP hP dP).eval inp = f := by
    simp only [preservePayload,negP,gP,pP,qP,hP,dP,inp,Program.eval_fst,Program.eval_snd,
      Program.eval_arg,Program.eval_call,Program.eval_pair,Program.eval_ins,Program.eval_zero,
      Program.eval_plus,Program.eval_one,pi₁_pair,pi₂_pair,es,en,efP,efQ,efH,enH,
      ←emptyset_def,f,dh,axL,S,singleton_eq_insert]
  have eP : (andP pP hP).eval inp = (P ⋏ H).val := by simp [andP,pP,hP,inp,qqAnd]
  have eQ : (andP qP hP).eval inp = (Q ⋏ H).val := by simp [andP,qP,hP,inp,qqAnd]
  have ec : freshPayloadP.eval inp = sealExistsTransportP.eval ⟪G.val,(P ⋏ H).val,(Q ⋏ H).val,f⟫ := by
    simp only [freshPayloadP,Program.eval_call,Program.eval_pair,eP,eQ,ef]
    simp only [gP,inp,Program.eval_fst,Program.eval_arg,pi₁_pair]
  change PA.Proof (freshPayloadP.eval inp) _
  rw [ec]
  exact sealExistsTransportP_checked G (P ⋏ H) (Q ⋏ H) hF

private def payloadSourceP : Program :=
  .call sourceSeqP (.pair gP (.pair pP (.pair qP dP)))

private def payloadTargetP : Program :=
  .call targetP (.pair gP (.pair (andP pP hP) (.pair (andP qP hP) dP)))

private theorem payloadSourceP_exact (G : F V 0) (P Q H : F V 1) (d : V) :
    payloadSourceP.eval ⟪G.val,P.val,Q.val,H.val,d⟫ =
      insert (∼G.shift).val (insert (∼P.free).val ({Q.free.val}:V)) := by
  simp only [payloadSourceP,gP,pP,qP,dP,Program.eval_call,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
  exact sourceSeqP_exact G P Q d

private theorem payloadTargetP_exact (G : F V 0) (P Q H : F V 1) (d : V) :
    payloadTargetP.eval ⟪G.val,P.val,Q.val,H.val,d⟫ =
      (G ➝ (∃' (P ⋏ H)) ➝ (∃' (Q ⋏ H))).val := by
  have ep : (andP pP hP).eval ⟪G.val,P.val,Q.val,H.val,d⟫ = (P ⋏ H).val := by
    simp [andP,pP,hP,qqAnd]
  have eq : (andP qP hP).eval ⟪G.val,P.val,Q.val,H.val,d⟫ = (Q ⋏ H).val := by
    simp [andP,qP,hP,qqAnd]
  simp only [payloadTargetP,gP,dP,ep,eq,Program.eval_call,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
  exact targetP_exact G (P ⋏ H) (Q ⋏ H) d

def verifiesFreshPayload : Sentence ℒₒᵣ :=
  “∀ G P Q H d s t u v w,
    !(isSemiformula ℒₒᵣ).sigma 0 G ∧ !(isSemiformula ℒₒᵣ).sigma 1 P ∧
    !(isSemiformula ℒₒᵣ).sigma 1 Q ∧ !(isSemiformula ℒₒᵣ).sigma 1 H ∧
    !pairDef t H d ∧ !pairDef u Q t ∧ !pairDef v P u ∧ !pairDef w G v ∧
    !payloadSourceP.graph s w ∧ !((𝗣𝗔 : ArithmeticTheory).derivationOf).sigma d s →
    ∃ c f, !freshPayloadP.graph c w ∧ !payloadTargetP.graph f w ∧
      !((𝗣𝗔 : ArithmeticTheory).proof).sigma c f”

attribute [local irreducible] freshPayloadP payloadSourceP payloadTargetP in
theorem paVerifiesFreshPayload : (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesFreshPayload := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verifiesFreshPayload,models_iff,(Program.impl _).spec.iff]
  intro g p q h d s t u v w hG hP hQ hH ht hu hv hw hs hd
  subst t u v w s
  let G : F M 0 := ⟨g,by simpa using hG⟩
  let P : F M 1 := ⟨p,by simpa using hP⟩
  let Q : F M 1 := ⟨q,by simpa using hQ⟩
  let H : F M 1 := ⟨h,by simpa using hH⟩
  change PA.DerivationOf d (payloadSourceP.eval ⟪G.val,P.val,Q.val,H.val,d⟫) at hd
  rw [payloadSourceP_exact] at hd
  change PA.Proof (freshPayloadP.eval ⟪G.val,P.val,Q.val,H.val,d⟫)
    (payloadTargetP.eval ⟪G.val,P.val,Q.val,H.val,d⟫)
  rw [payloadTargetP_exact]
  exact freshPayloadP_checked G P Q H hd

end
end PropSnd.NumeralRule.NativeFreshTransport
