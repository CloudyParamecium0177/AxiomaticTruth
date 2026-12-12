import PropSnd.NumeralRule.NativeUniversalIntroPR

/-! A checked narrow open consequence for fresh existential clauses.
The antecedent guard can itself have native free names. The input sequent
uses their actual shifts before the new witness is opened. -/
namespace PropSnd.NumeralRule.NativeFreshTransport
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeOpen NativeShiftProgram FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 950000

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (i : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ i

private def node (s : Program) (k : Nat) (z : Program) :=
  Program.plus (.pair s (.pair (.constant k) z)) .one
private def mkOr (p q : Program) := Program.plus (.pair (.constant 5) (.pair p q)) .one
private def mkQuant (k : Nat) (p : Program) := Program.plus (.pair (.constant k) p) .one
private def negate (p : Program) := Program.call nativeNegProgram p
private def openP (p : Program) := Program.call freeP p
private def sh (p : Program) := Program.call shiftFormulaP p
private def eigenP : Program := .plus (.pair .one .zero) .one

/-- Input ⟪G,P,Q,d⟫. Given eigen sequent d at
{¬shift G, ¬free P, free Q}, output a proof of the native formula
G→(∃P→∃Q). No closure assumption on old free names. -/
def sealExistsTransportP : Program :=
  let G := Program.fst .arg
  let P := Program.fst (.snd .arg)
  let Q := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let nG := negate G
  let nP := negate P
  let L := mkQuant 6 nP
  let R := mkQuant 7 Q
  let I := mkOr L R
  let O := mkOr nG I
  let S := Program.ins O .zero
  let E := Program.ins nG (.ins I S)
  let D := Program.ins L (.ins R E)
  let T := Program.ins (openP nP) (.call shiftSetP D)
  let dw := node (.ins (openP Q) T) 6 d
  let de := node T 5 (.pair (sh Q) (.pair eigenP dw))
  let da := node D 4 (.pair nP de)
  let dI := node E 3 (.pair L (.pair R da))
  node S 3 (.pair nG (.pair I dI))

theorem sealExistsTransportP_primrec : Primrec (Native.run sealExistsTransportP) :=
  Native.run_primrec _

open private seqAll from PropSnd.NumeralRule.NativeQuantifierTranspose

attribute [local irreducible] shiftFormulaP shiftSetP nativeNegProgram freeP in
theorem sealExistsTransportP_checked (G : F V 0) (P Q : F V 1) {d : V}
    (hd : PA.DerivationOf d
      (insert (∼G.shift).val (insert (∼P.free).val ({Q.free.val}:V)))) :
    PA.Proof (sealExistsTransportP.eval ⟪G.val,P.val,Q.val,d⟫)
      (G ➝ (∃' P) ➝ (∃' Q)).val := by
  let nG : F V 0 := ∼G
  let nP : F V 1 := ∼P
  let L : F V 0 := ∀' nP
  let R : F V 0 := ∃' Q
  let I : F V 0 := L ⋎ R
  let O : F V 0 := nG ⋎ I
  let S : V := {O.val}
  let E : V := insert nG.val (insert I.val S)
  let D : V := insert L.val (insert R.val E)
  let T : V := insert nP.free.val (setShift ℒₒᵣ D)
  let x : Bootstrapping.Term V ℒₒᵣ := Bootstrapping.Semiterm.fvar 0
  let dw := wkRule (insert Q.free.val T) d
  let de := exIntro T Q.shift.val x.val dw
  let da := allIntro D nP.val de
  let dI := orIntro E L.val R.val da
  let dO := orIntro S nG.val I.val dI
  have g0 : IsFormula ℒₒᵣ G.val := G.isSemiformula
  have p1 : IsSemiformula ℒₒᵣ 1 P.val := by exact_mod_cast P.isSemiformula
  have q1 : IsSemiformula ℒₒᵣ 1 Q.val := by exact_mod_cast Q.isSemiformula
  have ng0 : IsFormula ℒₒᵣ nG.val := nG.isSemiformula
  have np1 : IsSemiformula ℒₒᵣ 1 nP.val := by exact_mod_cast nP.isSemiformula
  have l0 : IsFormula ℒₒᵣ L.val := L.isSemiformula
  have r0 : IsFormula ℒₒᵣ R.val := R.isSemiformula
  have i0 : IsFormula ℒₒᵣ I.val := I.isSemiformula
  have o0 : IsFormula ℒₒᵣ O.val := O.isSemiformula
  have hE : IsFormulaSet ℒₒᵣ E := by simp [E,S,ng0,i0,o0]
  have hD : IsFormulaSet ℒₒᵣ D := by simp [D,l0,r0,hE]
  have hT : IsFormulaSet ℒₒᵣ T := by
    simp [T,hD,np1.free]
  have hRe : qqEx Q.shift.val ∈ T := by
    apply mem_bitInsert_iff.mpr
    right
    apply (mem_setShift_iff (L:=ℒₒᵣ)).mpr
    refine ⟨R.val,by simp [D],?_⟩
    change (∃' Q.shift : F V 0).val = R.shift.val
    simp [R]
  have hGe : (∼G.shift).val ∈ T := by
    apply mem_bitInsert_iff.mpr
    right
    apply (mem_setShift_iff (L:=ℒₒᵣ)).mpr
    refine ⟨nG.val,by simp [D,E],?_⟩
    change (∼G.shift).val = nG.shift.val
    simp [nG]
  have hNe : (∼P.free).val = nP.free.val := by
    simp [nP,Bootstrapping.Semiformula.free]
  have hSub : insert (∼G.shift).val (insert (∼P.free).val ({Q.free.val}:V)) ⊆ insert Q.free.val T := by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl | rfl
    · exact mem_bitInsert_iff.mpr (Or.inr hGe)
    · apply mem_bitInsert_iff.mpr
      right
      change (∼P.free).val ∈ T
      rw [hNe]
      exact mem_insert _ _
    · exact mem_insert _ _
  have hWf : IsFormulaSet ℒₒᵣ (insert Q.free.val T) := by simp [hT,q1.free]
  have hDw : PA.DerivationOf dw (insert Q.free.val T) :=
    ⟨by simp [dw],Theory.Derivation.wkRule hWf hSub hd⟩
  have hx : IsTerm ℒₒᵣ x.val := by exact_mod_cast x.isSemiterm
  have hQf : Q.free.val = substs1 ℒₒᵣ x.val Q.shift.val := rfl
  have hDe : PA.DerivationOf de T :=
    ⟨by simp [de],Theory.Derivation.exIntro hRe hx (hQf ▸ hDw)⟩
  have hDa : Derivation 0 da ∧ fstIdx da = D := by
    have he : FinitePAProof.Derivation 0 de := (derivation_empty de).mpr hDe.2
    have hp := seqAll (K:=(0:V)) hD (show ^∀ nP.val ∈ D by simp [D,L]) ⟨hDe.1,he⟩
    exact ⟨hp.2,hp.1⟩
  have hDai : PA.DerivationOf da D := ⟨hDa.2,(derivation_empty da).mp hDa.1⟩
  have hDi : PA.DerivationOf dI E :=
    ⟨by simp [dI],Theory.Derivation.orIntro (by simp [I,E]) hDai⟩
  have hDo : PA.Proof dO O.val :=
    ⟨by simp [dO,S],Theory.Derivation.orIntro (by simp [S,O]) hDi⟩
  have eG : nativeNegProgram.eval G.val = nG.val := nativeNegCode_exact g0.isUFormula
  have eP : nativeNegProgram.eval P.val = nP.val := nativeNegCode_exact p1.isUFormula
  have eShiftQ : shiftFormulaP.eval Q.val = shift ℒₒᵣ Q.val := shiftFormulaOut_exact Q.val q1.isUFormula
  have eFreeN : freeP.eval (neg ℒₒᵣ P.val) = free ℒₒᵣ (neg ℒₒᵣ P.val) := freeP_exact np1
  have eSS := shiftSetP_exact D hD
  simp only [D,E,S,O,I,L,R,nG,nP,Bootstrapping.Semiformula.val_neg,
    Bootstrapping.Semiformula.val_or,Bootstrapping.Semiformula.val_all,
    Bootstrapping.Semiformula.val_ex,qqOr,qqAll,qqEx,singleton_eq_insert,emptyset_def] at eSS
  have eCode : sealExistsTransportP.eval ⟪G.val,P.val,Q.val,d⟫ = dO := by
    simp [sealExistsTransportP,node,mkOr,mkQuant,negate,openP,sh,eigenP,
      eG,eP,eShiftQ,eFreeN,freeP_exact q1,eSS,
      nG,nP,L,R,I,O,S,E,D,T,x,dw,de,da,dI,dO,qqOr,qqAll,qqEx,qqFvar,
      orIntro,allIntro,exIntro,wkRule,singleton_eq_insert,emptyset_def]
  have eTarget : O.val = (G ➝ (∃' P) ➝ (∃' Q)).val := by
    have en : neg ℒₒᵣ (qqEx P.val) = qqAll (neg ℒₒᵣ P.val) := neg_ex p1.isUFormula
    simp only [O,I,L,R,nG,nP,Bootstrapping.Semiformula.imp_def,Bootstrapping.Semiformula.val_or,
      Bootstrapping.Semiformula.val_all,Bootstrapping.Semiformula.val_ex,Bootstrapping.Semiformula.val_neg,en]
  rw [eCode,←eTarget]
  exact hDo

private def sourceSeqP : Program :=
  let G := Program.fst .arg
  let P := Program.fst (.snd .arg)
  let Q := Program.fst (.snd (.snd .arg))
  .ins (negate (sh G)) (.ins (negate (openP P)) (.ins (openP Q) .zero))

private def targetP : Program :=
  let G := Program.fst .arg
  let P := Program.fst (.snd .arg)
  let Q := Program.fst (.snd (.snd .arg))
  mkOr (negate G) (mkOr (mkQuant 6 (negate P)) (mkQuant 7 Q))

private theorem sourceSeqP_exact (G : F V 0) (P Q : F V 1) (d : V) :
    sourceSeqP.eval ⟪G.val,P.val,Q.val,d⟫ =
      insert (∼G.shift).val (insert (∼P.free).val ({Q.free.val}:V)) := by
  have hP : IsSemiformula ℒₒᵣ 1 P.val := by exact_mod_cast P.isSemiformula
  have hQ : IsSemiformula ℒₒᵣ 1 Q.val := by exact_mod_cast Q.isSemiformula
  have hs : shiftFormulaP.eval G.val = G.shift.val :=
    shiftFormulaOut_exact G.val G.isSemiformula.isUFormula
  have eG : nativeNegProgram.eval (shift ℒₒᵣ G.val) = neg ℒₒᵣ (shift ℒₒᵣ G.val) :=
    nativeNegCode_exact G.shift.isSemiformula.isUFormula
  have eP : nativeNegProgram.eval (free ℒₒᵣ P.val) = neg ℒₒᵣ (free ℒₒᵣ P.val) :=
    nativeNegCode_exact P.free.isSemiformula.isUFormula
  simp [sourceSeqP,negate,sh,openP,hs,freeP_exact hP,freeP_exact hQ,eG,eP,
    singleton_eq_insert,emptyset_def]

private theorem targetP_exact (G : F V 0) (P Q : F V 1) (d : V) :
    targetP.eval ⟪G.val,P.val,Q.val,d⟫ = (G ➝ (∃' P) ➝ (∃' Q)).val := by
  have hP : IsSemiformula ℒₒᵣ 1 P.val := by exact_mod_cast P.isSemiformula
  have eG : nativeNegProgram.eval G.val = neg ℒₒᵣ G.val :=
    nativeNegCode_exact G.isSemiformula.isUFormula
  have eP : nativeNegProgram.eval P.val = neg ℒₒᵣ P.val := nativeNegCode_exact hP.isUFormula
  simp [targetP,negate,mkOr,mkQuant,eG,eP,qqOr,qqAll,qqEx,
    Bootstrapping.Semiformula.imp_def]

def verifiesSealExistsTransport : Sentence ℒₒᵣ :=
  “∀ G P Q d s t u v,
    !(isSemiformula ℒₒᵣ).sigma 0 G ∧ !(isSemiformula ℒₒᵣ).sigma 1 P ∧
    !(isSemiformula ℒₒᵣ).sigma 1 Q ∧ !pairDef t Q d ∧ !pairDef u P t ∧
    !pairDef v G u ∧ !sourceSeqP.graph s v ∧ !((𝗣𝗔 : ArithmeticTheory).derivationOf).sigma d s →
    ∃ c f, !sealExistsTransportP.graph c v ∧ !targetP.graph f v ∧
      !((𝗣𝗔 : ArithmeticTheory).proof).sigma c f”

attribute [local irreducible] sealExistsTransportP sourceSeqP targetP in
theorem paVerifiesSealExistsTransport : (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesSealExistsTransport := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [verifiesSealExistsTransport,models_iff,(Program.impl _).spec.iff]
  intro g p q d s t u v hG hP hQ ht hu hv hs hd
  subst t u v s
  let G : F M 0 := ⟨g,by simpa using hG⟩
  let P : F M 1 := ⟨p,by simpa using hP⟩
  let Q : F M 1 := ⟨q,by simpa using hQ⟩
  change PA.DerivationOf d (sourceSeqP.eval ⟪G.val,P.val,Q.val,d⟫) at hd
  rw [sourceSeqP_exact] at hd
  change PA.Proof (sealExistsTransportP.eval ⟪G.val,P.val,Q.val,d⟫)
    (targetP.eval ⟪G.val,P.val,Q.val,d⟫)
  rw [targetP_exact]
  exact sealExistsTransportP_checked G P Q hd

end
end PropSnd.NumeralRule.NativeFreshTransport
