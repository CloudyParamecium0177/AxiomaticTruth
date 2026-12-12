import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeFreshPayloadPR
import PropSnd.NumeralRule.NativeFreshArithmeticPR
import PropSnd.NumeralRule.NativeUnsealImpTwoPR
import PropSnd.NumeralRule.NativeVectorSubstitution
import PropSnd.NumeralRule.NativeLiteralPairProof
import PropSnd.NumeralRule.PositiveHistoryOpenFreshProof

namespace PropSnd.NumeralRule.NativeFreshArithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Witness PositiveHistory
open NativeFixedNormalize FinitePAProof NativeFreshTransport NativeOpen NativeShiftProgram NativeVectorSubstitution
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1250000

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (i : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ i
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ

open private arr adj from PropSnd.NumeralRule.NativeLiteralPairProof
open private openTerminalMatrix openImpGraph_shift openSentGuard_shift
  openVectorCheck_shift openTerminalMatrix_free from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof

private abbrev IG := normalFormula vectorImpGraph
private abbrev SG := normalFormula PropSnd.Arithmetic.sentenceDef
private abbrev VG := normalFormula WitnessVectorBase.vectorNamedProvability
private abbrev NT := normalFormula (Internal.terminal WitnessVectorBase.vectorNamedProvability)

private def quoteNat {n : Nat} (B : Semisentence ℒₒᵣ n) : Nat := ⌜B⌝

private def mkSubst {n : Nat} (B : Semisentence ℒₒᵣ n) (w : Program) : Program :=
  .call vectorSubstP (.pair w (.constant (quoteNat B)))

private theorem mkSubst_exact {n k : Nat} (B : Semisentence ℒₒᵣ n) (w : Program) (inp : V)
    (u : Bootstrapping.SemitermVec V ℒₒᵣ n k) (e : w.eval inp = u.val) :
    (mkSubst B w).eval inp = ((⌜B⌝ : F V n).subst u).val := by
  have eb : (↑(quoteNat B) : V) = (⌜B⌝ : F V n).val :=
    FirstOrder.Sentence.coe_quote_eq_quote (V:=V) B
  have H := vectorSubstOut_exact u.isSemitermVec (⌜B⌝ : F V n).isSemiformula.isUFormula
  simp only [mkSubst,Program.eval_call,Program.eval_pair,Program.eval_constant,e,eb]
  exact H

private def inK := Program.fst .arg
private def inP := Program.fst (.snd .arg)
private def inQ := Program.fst (.snd (.snd .arg))
private def inA := Program.fst (.snd (.snd (.snd .arg)))
private def inH := Program.snd (.snd (.snd (.snd .arg)))
private def open0 := Program.plus (.pair .one .zero) .one
private def bound0 := Program.plus (.pair .zero .zero) .one
private def mkAnd (p q : Program) := Program.plus (.pair (.constant 4) (.pair p q)) .one
private def negP (p : Program) := Program.call nativeNegProgram p
private def pOr (p q : Program) := Program.plus (.pair (.constant 5) (.pair p q)) .one
private def mkExists (p : Program) := Program.plus (.pair (.constant 7) p) .one

private def gP : Program := mkAnd (mkSubst IG (arr [inA,inP,inQ]))
  (mkAnd (mkSubst SG (arr [inQ])) (mkSubst VG (arr [inK,inA])))

private def matrixP (p : Program) : Program := mkSubst NT
  (arr [.call boundShiftTermP inK,.call boundShiftTermP p,bound0])

private def eigenStateP : Program := .call freshArithmeticStateP
  (.pair (.call shiftTermP inA) (.pair open0
    (.pair (.call shiftTermP inQ) (.pair (.call shiftTermP inP) (.call shiftTermP inK)))))

private def eigenProofP : Program := .call unsealImpTwoP
  (.pair (.call shiftFormulaP gP) (.pair (.call freeP (matrixP inP))
    (.pair (.call freeP (matrixP inQ)) (.fst eigenStateP))))

/-- Exact dynamic fresh clause transport, with arbitrary open arithmetic
terms K,p,q,a and identical internally-coded query matrix H. -/
def freshPostcomposeP : Program := .call freshPayloadP
  (.pair gP (.pair (matrixP inP) (.pair (matrixP inQ) (.pair inH eigenProofP))))

theorem freshPostcomposeP_primrec : Primrec (Native.run freshPostcomposeP) :=
  Native.run_primrec _

private def terminalP_F (K p q a : T V) (H : F V 1) : F V 0 :=
  openConjGuard K p q a ➝
    (∃' (openTerminalMatrix K p ⋏ H)) ➝ (∃' (openTerminalMatrix K q ⋏ H))

attribute [local irreducible] vectorSubstP boundShiftTermP in
private theorem freshChart (K p q a : T V) (H : F V 1) :
    let inp : V := ⟪K.val,p.val,q.val,a.val,H.val⟫
    gP.eval inp = (openConjGuard K p q a).val ∧
      (matrixP inP).eval inp = (openTerminalMatrix K p).val ∧
      (matrixP inQ).eval inp = (openTerminalMatrix K q).val := by
  let inp : V := ⟪K.val,p.val,q.val,a.val,H.val⟫
  let G := openConjGuard K p q a
  let P := openTerminalMatrix K p
  let Q := openTerminalMatrix K q
  have e1 : (arr [inA,inP,inQ]).eval inp =
      Bootstrapping.SemitermVec.val (V := V) (L := ℒₒᵣ) (k := 3) (n := 0) ![a,p,q] := by
    simp [arr,adj,inp,inA,inP,inQ,←adjoin_def]
  have e2 : (arr [inQ]).eval inp =
      Bootstrapping.SemitermVec.val (V := V) (L := ℒₒᵣ) (k := 1) (n := 0) ![q] := by
    simp [arr,adj,inp,inQ,←adjoin_def]
  have e3 : (arr [inK,inA]).eval inp =
      Bootstrapping.SemitermVec.val (V := V) (L := ℒₒᵣ) (k := 2) (n := 0) ![K,a] := by
    simp [arr,adj,inp,inK,inA,←adjoin_def]
  have eg : gP.eval inp = G.val := by
    simp [gP,mkAnd,mkSubst_exact IG _ _ _ e1,mkSubst_exact SG _ _ _ e2,mkSubst_exact VG _ _ _ e3,
      G,openConjGuard,openImpGraph,openSentGuard,openVectorCheck,qqAnd]
  have eb (p₀ : Program) (t : T V) (et : p₀.eval inp = t.val) :
      (matrixP p₀).eval inp = (openTerminalMatrix K t).val := by
    have ek : boundShiftTermP.eval K.val = K.bShift.val :=
      boundShiftTermOut_exact K.val K.isSemiterm.isUTerm
    have es : boundShiftTermP.eval t.val = t.bShift.val :=
      boundShiftTermOut_exact t.val t.isSemiterm.isUTerm
    have e : (arr [.call boundShiftTermP inK,.call boundShiftTermP p₀,bound0]).eval inp =
        Bootstrapping.SemitermVec.val (V := V) (L := ℒₒᵣ) (k := 3) (n := 1)
          ![K.bShift,t.bShift,Bootstrapping.Semiterm.bvar 0] := by
      simp [arr,adj,inp,inK,et,ek,es,bound0,←adjoin_def]
      rfl
    exact mkSubst_exact NT _ _ _ e
  have ep : (matrixP inP).eval inp = P.val := eb inP p (by simp [inp,inP])
  have eq : (matrixP inQ).eval inp = Q.val := eb inQ q (by simp [inp,inQ])
  exact ⟨eg,ep,eq⟩

attribute [local irreducible] freshPayloadP unsealImpTwoP freshArithmeticStateP
  vectorSubstP shiftFormulaP shiftTermP boundShiftTermP freeP in
theorem freshPostcomposeP_checked (K p q a : T V) (H : F V 1) :
    PA.Proof (freshPostcomposeP.eval ⟪K.val,p.val,q.val,a.val,H.val⟫)
      (terminalP_F K p q a H).val := by
  let inp : V := ⟪K.val,p.val,q.val,a.val,H.val⟫
  let G := openConjGuard K p q a
  let P := openTerminalMatrix K p
  let Q := openTerminalMatrix K q
  let x : T V := Bootstrapping.Semiterm.fvar 0
  obtain ⟨eg,ep,eq⟩ := freshChart K p q a H
  change gP.eval inp = G.val at eg
  change (matrixP inP).eval inp = P.val at ep
  change (matrixP inQ).eval inp = Q.val at eq
  have es (t : T V) : shiftTermP.eval t.val = t.shift.val :=
    shiftTermOut_exact t.val t.isSemiterm.isUTerm
  have esP : eigenStateP.eval inp =
      freshArithmeticStateP.eval ⟪a.shift.val,x.val,q.shift.val,p.shift.val,K.shift.val⟫ := by
    simp [eigenStateP,es,open0,x,qqFvar,inp,inA,inQ,inP,inK]
  let st := eigenStateP.eval inp
  have HS := freshArithmeticStateP_checked K.shift p.shift q.shift x a.shift
  dsimp only at HS
  rw [←esP] at HS
  have cG : openConjGuard K.shift p.shift q.shift a.shift = G.shift := by
    simp [G,openConjGuard,openImpGraph_shift,openSentGuard_shift,openVectorCheck_shift]
  have cP : openTerminalAt K.shift p.shift x = P.free := (openTerminalMatrix_free K p).symm
  have cQ : openTerminalAt K.shift q.shift x = Q.free := (openTerminalMatrix_free K q).symm
  have H0 : Proof 0 (π₁ st) (G.shift ➝ P.free ➝ Q.free).val := by
    have e := HS.1
    simp only [openConjPostcompose,cG,cP,cQ] at e
    exact e ▸ HS.2
  have H1 := unsealImpTwoP_checked G.shift.isSemiformula P.free.isSemiformula Q.free.isSemiformula H0
  have hP : IsSemiformula ℒₒᵣ 1 P.val := by exact_mod_cast P.isSemiformula
  have hQ : IsSemiformula ℒₒᵣ 1 Q.val := by exact_mod_cast Q.isSemiformula
  have eS : shiftFormulaP.eval G.val = G.shift.val :=
    shiftFormulaOut_exact G.val G.isSemiformula.isUFormula
  have ed : eigenProofP.eval inp =
      unsealImpTwoP.eval ⟪G.shift.val,P.free.val,Q.free.val,π₁ st⟫ := by
    simp only [eigenProofP,Program.eval_call,Program.eval_pair,Program.eval_fst,
      eg,ep,eq,freeP_exact hP,freeP_exact hQ,eS,st]
    rfl
  have he : freshPostcomposeP.eval inp =
      freshPayloadP.eval ⟪G.val,P.val,Q.val,H.val,eigenProofP.eval inp⟫ := by
    simp only [freshPostcomposeP,Program.eval_call,Program.eval_pair,eg,ep,eq]
    simp only [inH,inp,Program.eval_snd,Program.eval_arg,pi₂_pair]
  change PA.Proof (freshPostcomposeP.eval inp) (G ➝ (∃' (P ⋏ H)) ➝ (∃' (Q ⋏ H))).val
  rw [he,ed]
  exact freshPayloadP_checked G P Q H H1

def freshPostcomposeTargetP : Program :=
  let x := mkExists (mkAnd (matrixP inP) inH)
  let y := mkExists (mkAnd (matrixP inQ) inH)
  pOr (negP gP) (pOr (negP x) y)

attribute [local irreducible] nativeNegProgram in
theorem freshPostcomposeTargetP_exact (K p q a : T V) (H : F V 1) :
    freshPostcomposeTargetP.eval ⟪K.val,p.val,q.val,a.val,H.val⟫ =
      (terminalP_F K p q a H).val := by
  let inp : V := ⟪K.val,p.val,q.val,a.val,H.val⟫
  let G := openConjGuard K p q a
  let P := openTerminalMatrix K p
  let Q := openTerminalMatrix K q
  obtain ⟨eg,ep,eq⟩ := freshChart K p q a H
  change gP.eval inp = G.val at eg
  change (matrixP inP).eval inp = P.val at ep
  change (matrixP inQ).eval inp = Q.val at eq
  let X : F V 0 := ∃' (P ⋏ H)
  let Y : F V 0 := ∃' (Q ⋏ H)
  have eX : (mkExists (mkAnd (matrixP inP) inH)).eval inp = X.val := by
    simp [mkExists,mkAnd,ep,X,qqAnd,qqEx,inH,inp]
  have eY : (mkExists (mkAnd (matrixP inQ) inH)).eval inp = Y.val := by
    simp [mkExists,mkAnd,eq,Y,qqAnd,qqEx,inH,inp]
  have enG : nativeNegProgram.eval G.val = neg ℒₒᵣ G.val :=
    nativeNegCode_exact G.isSemiformula.isUFormula
  have enX : nativeNegProgram.eval X.val = neg ℒₒᵣ X.val :=
    nativeNegCode_exact X.isSemiformula.isUFormula
  change freshPostcomposeTargetP.eval inp = (G ➝ X ➝ Y).val
  simp only [freshPostcomposeTargetP,pOr,negP,Program.eval_plus,Program.eval_pair,
    Program.eval_call,Program.eval_constant,Program.eval_one,eX,eY,eg,enG,enX]
  rfl

def verifiesFreshPostcompose : Sentence ℒₒᵣ :=
  “∀ K p q a H t u v w,
    !(isSemiterm ℒₒᵣ).sigma 0 K ∧ !(isSemiterm ℒₒᵣ).sigma 0 p ∧
    !(isSemiterm ℒₒᵣ).sigma 0 q ∧ !(isSemiterm ℒₒᵣ).sigma 0 a ∧
    !(isSemiformula ℒₒᵣ).sigma 1 H ∧
    !pairDef t a H ∧ !pairDef u q t ∧ !pairDef v p u ∧ !pairDef w K v →
    ∃ d f, !freshPostcomposeP.graph d w ∧ !freshPostcomposeTargetP.graph f w ∧
      !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

attribute [local irreducible] freshPostcomposeP freshPostcomposeTargetP in
theorem paVerifiesFreshPostcompose : (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesFreshPostcompose := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro Z _ _
  simp [verifiesFreshPostcompose,models_iff,(Program.impl _).spec.iff]
  intro K p q a H t u v w hK hp hq ha hH ht hu hv hw
  subst t u v w
  let Kt : T Z := ⟨K,hK⟩
  let pt : T Z := ⟨p,hp⟩
  let qt : T Z := ⟨q,hq⟩
  let at' : T Z := ⟨a,ha⟩
  let Hf : F Z 1 := ⟨H,by simpa using hH⟩
  change PA.Proof (freshPostcomposeP.eval ⟪Kt.val,pt.val,qt.val,at'.val,Hf.val⟫)
    (freshPostcomposeTargetP.eval ⟪Kt.val,pt.val,qt.val,at'.val,Hf.val⟫)
  rw [freshPostcomposeTargetP_exact]
  exact freshPostcomposeP_checked Kt pt qt at' Hf

end
end PropSnd.NumeralRule.NativeFreshArithmetic