import PropSnd.NumeralRule.FinitePremiseReverse
import PropSnd.NumeralRule.NativeNegPR
import PropSnd.NumeralRule.NamedFormulaProgram

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private SequentProof seq_and seq_EM seq_cut seq_weaken from PropSnd.NumeralRule.FinitePremiseReverse

private def impUse (s a b d : Program) : Program :=
  let I := .plus (.pair (.constant 5) (.pair (.call nativeNegProgram a) b)) .one
  let N := .call nativeNegProgram I
  let R := .ins N s
  let ax (x t : Program) := .plus (.pair t (.pair .zero x)) .one
  let u := ax a (.ins a R)
  let v := ax b (.ins (.call nativeNegProgram b) R)
  let w := .plus (.pair R (.pair (.constant 2) (.pair a (.pair (.call nativeNegProgram b) (.pair u v))))) .one
  let e := .plus (.pair (.ins I s) (.pair (.constant 6) d)) .one
  .plus (.pair s (.pair (.constant 8) (.pair I (.pair e w)))) .one

theorem impUse_ok {K s a b d : V}
    (hs : IsFormulaSet ℒₒᵣ s) (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b)
    (hA : neg ℒₒᵣ a ∈ s) (hB : b ∈ s)
    (hd : Proof K d (neg ℒₒᵣ a ^⋎ b)) :
    SequentProof K
      ((impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))
          ) (.snd (.snd (.snd .arg)))).eval ⟪s,a,b,d⟫) s := by
  let I : V := neg ℒₒᵣ a ^⋎ b
  let N : V := neg ℒₒᵣ I
  let R : V := insert N s
  have hI : IsFormula ℒₒᵣ I := by simp [I,ha,hb]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,N,hI,hs]
  have eN : N = a ^⋏ neg ℒₒᵣ b := by
    unfold N I
    rw [neg_or ha.neg.isUFormula hb.isUFormula,ha.isUFormula.neg_neg]
  have he : (impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))
          (.snd (.snd (.snd .arg)))).eval ⟪s,a,b,d⟫ =
      cutRule s I (wkRule (insert I s) d)
        (andIntro R a (neg ℒₒᵣ b) (axL (insert a R) a) (axL (insert (neg ℒₒᵣ b) R) b)) := by
    have ea : nativeNegProgram.eval a = neg ℒₒᵣ a := nativeNegCode_exact ha.isUFormula
    have eb : nativeNegProgram.eval b = neg ℒₒᵣ b := nativeNegCode_exact hb.isUFormula
    have eI : nativeNegProgram.eval (⟪5, ⟪neg ℒₒᵣ a,b⟫⟫+1) = neg ℒₒᵣ I := nativeNegCode_exact hI.isUFormula
    simp [impUse,qqOr,I,N,R,cutRule,wkRule,andIntro,axL,ea,eb,eI]
  rw [he]
  apply seq_cut hs
  · apply seq_weaken (by simp [hI,hs]) _ hd
    intro x hx
    simp at hx
    simp [hx,I]
  · apply seq_and hR (by rw [←eN]; simp [R])
    · exact seq_EM (by simp [hR,ha]) (by simp)
        (by simp [R,hA])
    · exact seq_EM (by simp [hR,hb]) (by simp [R,hB]) (by simp)

private def disj (x y : Program) : Program := .plus (.pair (.constant 5) (.pair x y)) .one

/-- Compose two actual ordinary proofs, retaining the original PA checker
and allowing arbitrary internal (open) well-formed formulas. -/
def composeImpProgram : Program :=
  let A := .fst .arg
  let B := .fst (.snd .arg)
  let C := .fst (.snd (.snd .arg))
  let d := .fst (.snd (.snd (.snd .arg)))
  let e := .snd (.snd (.snd (.snd .arg)))
  let nA := .call nativeNegProgram A
  let nB := .call nativeNegProgram B
  let F := disj nA C
  let S := .ins F .zero
  let R := .ins nA (.ins C S)
  let L := impUse (.ins B R) A B d
  let J := impUse (.ins nB R) B C e
  let W := .plus (.pair R (.pair (.constant 8) (.pair B (.pair L J)))) .one
  .plus (.pair S (.pair (.constant 3) (.pair nA (.pair C W)))) .one

def composeImpCode (a b c d e : V) : V := composeImpProgram.eval ⟪a,b,c,d,e⟫

theorem composeImpProgram_primrec : Primrec (Native.run composeImpProgram) :=
  Native.run_primrec _

theorem composeImpCode_ok {K a b c d e : V}
    (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b) (hc : IsFormula ℒₒᵣ c)
    (hd : Proof K d (neg ℒₒᵣ a ^⋎ b)) (he : Proof K e (neg ℒₒᵣ b ^⋎ c)) :
    Proof K (composeImpCode a b c d e) (neg ℒₒᵣ a ^⋎ c) := by
  let F : V := neg ℒₒᵣ a ^⋎ c
  let S : V := {F}
  let R : V := insert (neg ℒₒᵣ a) (insert c S)
  let L := (impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))
    (.snd (.snd (.snd .arg)))).eval ⟪insert b R,a,b,d⟫
  let J := (impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))
    (.snd (.snd (.snd .arg)))).eval ⟪insert (neg ℒₒᵣ b) R,b,c,e⟫
  have hF : IsFormula ℒₒᵣ F := by simp [F,ha,hc]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,S,hF,ha,hc]
  have hL : SequentProof K L (insert b R) :=
    impUse_ok (by simp [hb,hR]) ha hb (by simp [R]) (by simp) hd
  have hJ : SequentProof K J (insert (neg ℒₒᵣ b) R) :=
    impUse_ok (by simp [hb,hR]) hb hc (by simp) (by simp [R]) he
  have hW := seq_cut hR hL hJ
  have ea : nativeNegProgram.eval a = neg ℒₒᵣ a := nativeNegCode_exact ha.isUFormula
  have eb : nativeNegProgram.eval b = neg ℒₒᵣ b := nativeNegCode_exact hb.isUFormula
  have eq : composeImpCode a b c d e = orIntro S (neg ℒₒᵣ a) c (cutRule R b L J) := by
    simp [composeImpCode,composeImpProgram,impUse,disj,F,S,R,L,J,ea,eb,
      qqOr,orIntro,cutRule,singleton_eq_insert,emptyset_def]
  rw [eq]
  exact ⟨by simp [S,F], (derivation_cases _ _).mpr ⟨by simp [S,hF],
    .inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,by simp [S,F],hW⟩)))⟩⟩

/-- Exact primitive-recursive terminal postcomposition in the named
code chart. Formula codes and proof codes share the same PA checker;
the axiom list K is untouched. -/
def namedTerminalComposeP : Program :=
  .call composeImpProgram
    (.pair (.call NamedEncode.encodeFormulaP (.fst .arg))
    (.pair (.call NamedEncode.encodeFormulaP (.fst (.snd .arg)))
    (.pair (.call NamedEncode.encodeFormulaP (.fst (.snd (.snd .arg))))
       (.snd (.snd (.snd .arg))))))

theorem namedTerminalComposeP_primrec : Primrec (Native.run namedTerminalComposeP) :=
  Native.run_primrec _

theorem namedTerminalComposeP_ok {K a b c d e : V}
    (hd : Proof K d (NamedEncode.encodeFormula (Code.imp a b)))
    (he : Proof K e (NamedEncode.encodeFormula (Code.imp b c))) :
    Proof K (namedTerminalComposeP.eval ⟪a,b,c,d,e⟫)
      (NamedEncode.encodeFormula (Code.imp a c)) := by
  have hn (p q : V) :
      NamedEncode.encodeFormula (Code.imp p q) =
      neg ℒₒᵣ (NamedEncode.encodeFormula p) ^⋎ NamedEncode.encodeFormula q := by
    rw [NamedEncode.encode_imp,(NamedEncode.encode_signed p).2.2]
  rw [hn] at hd he ⊢
  simpa [namedTerminalComposeP,composeImpCode,NamedEncode.encodeFormulaP_exact] using
    composeImpCode_ok (NamedEncode.encode_signed a).1 (NamedEncode.encode_signed b).1
      (NamedEncode.encode_signed c).1 hd he

end
end PropSnd.NumeralRule.FinitePAProof
