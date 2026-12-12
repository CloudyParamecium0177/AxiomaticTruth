import PropSnd.NumeralRule.NativeUnsealImpTwoPR
import PropSnd.NumeralRule.NativeSealTransportPR

namespace PropSnd.NumeralRule.NativeOpaqueCollapse
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

open private SequentProof seq_cut seq_weaken seq_EM from PropSnd.NumeralRule.FinitePremiseReverse
open private impUse from PropSnd.NumeralRule.NativeStepTerminalCompose
open NativeFreshTransport (unsealImpTwoP unsealImpTwoP_checked)

private def node (s : Program) (k : Nat) (args : Program) :=
  Program.plus (.pair s (.pair (.constant k) args)) .one
private def bin (k : Nat) (x y : Program) :=
  Program.plus (.pair (.constant k) (.pair x y)) .one
private def negP (p : Program) := Program.call nativeNegProgram p
private def axP (s p : Program) := node s 0 p
private def wkP (s d : Program) := node s 6 d
private def orP (s p q d : Program) := node s 3 (.pair p (.pair q d))
private def andP (s p q d e : Program) := node s 2 (.pair p (.pair q (.pair d e)))
private def cutP (s p d e : Program) := node s 8 (.pair p (.pair d e))

private theorem seq_or {K s p q d : V}
    (hs : IsFormulaSet ℒₒᵣ s) (hin : (p ^⋎ q) ∈ s)
    (hd : SequentProof K d (insert p (insert q s))) :
    SequentProof K (orIntro s p q d) s := by
  exact ⟨by simp,(derivation_cases _ _).mpr
    ⟨by simp [hs],.inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,hin,hd⟩)))⟩⟩

def conjPairP : Program :=
  let p := Program.fst .arg
  let q := Program.fst (.snd .arg)
  let d := Program.fst (.snd (.snd .arg))
  let e := Program.snd (.snd (.snd .arg))
  let S := .ins (bin 4 p q) .zero
  andP S p q (wkP (.ins p S) d) (wkP (.ins q S) e)

theorem conjPairP_checked {K p q d e : V} (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (hd : Proof K d p) (he : Proof K e q) :
    Proof K (conjPairP.eval ⟪p,q,d,e⟫) (p ^⋏ q) := by
  simpa [conjPairP,conjProofCode,andP,wkP,node,bin,qqAnd,andIntro,wkRule,
    singleton_eq_insert,emptyset_def] using conjProofCode_ok hp hq hd he

def conjLeftP : Program :=
  let p := Program.fst .arg
  let q := Program.fst (.snd .arg)
  let d := Program.snd (.snd .arg)
  let C := bin 4 p q
  let S := .ins p .zero
  let R := .ins (negP C) S
  let np := negP p
  let nq := negP q
  cutP S C (wkP (.ins C S) d) (orP R np nq (axP (.ins np (.ins nq R)) p))

theorem conjLeftP_checked {K p q d : V} (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (hd : Proof K d (p ^⋏ q)) :
    Proof K (conjLeftP.eval ⟪p,q,d⟫) p := by
  let C := p ^⋏ q
  let S : V := {p}
  let R := insert (neg ℒₒᵣ C) S
  let T := insert (neg ℒₒᵣ p) (insert (neg ℒₒᵣ q) R)
  have nc : neg ℒₒᵣ C = neg ℒₒᵣ p ^⋎ neg ℒₒᵣ q := neg_and hp.isUFormula hq.isUFormula
  have hs : IsFormulaSet ℒₒᵣ S := by simp [S,hp]
  have hC : IsFormula ℒₒᵣ C := by simp [C,hp,hq]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,hC,hs]
  have hT : IsFormulaSet ℒₒᵣ T := by simp [T,hp,hq,hR]
  have hax : SequentProof K (axL T p) T :=
    seq_EM hT (by simp [T,R,S]) (by simp [T])
  have h2 : SequentProof K (orIntro R (neg ℒₒᵣ p) (neg ℒₒᵣ q) (axL T p)) R :=
    seq_or hR (by rw [←nc]; simp [R]) hax
  have h1 : SequentProof K (wkRule (insert C S) d) (insert C S) :=
    seq_weaken (by simp [hC,hs]) (by intro x hx; simp at hx; simp [hx,C]) hd
  have h := seq_cut hs h1 h2
  have ep : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
  have eq : nativeNegProgram.eval q = neg ℒₒᵣ q := nativeNegCode_exact hq.isUFormula
  have ec : nativeNegProgram.eval C = neg ℒₒᵣ C := nativeNegCode_exact hC.isUFormula
  have e : conjLeftP.eval ⟪p,q,d⟫ =
      cutRule S C (wkRule (insert C S) d) (orIntro R (neg ℒₒᵣ p) (neg ℒₒᵣ q) (axL T p)) := by
    simp [conjLeftP,cutP,wkP,orP,axP,bin,node,negP,qqAnd,cutRule,wkRule,orIntro,axL,
      ep,eq,show nativeNegProgram.eval (⟪4,⟪p,q⟫⟫+1) = _ from ec,C,S,R,T,singleton_eq_insert,emptyset_def]
  rw [e]
  exact h

/-- Discharge a proved middle antecedent of an implication without
postulating a substitution rule on the native proof checker. -/
def groundMiddleP : Program :=
  let h := Program.fst .arg
  let g := Program.fst (.snd .arg)
  let a := Program.fst (.snd (.snd .arg))
  let d := Program.fst (.snd (.snd (.snd .arg)))
  let e := Program.snd (.snd (.snd (.snd .arg)))
  let H := negP h
  let G := negP g
  let S := .ins (bin 5 H a) .zero
  let R := .ins H (.ins a S)
  let u := .call unsealImpTwoP (.pair h (.pair g (.pair a d)))
  orP S H a (cutP R g (wkP (.ins g R) e) (wkP (.ins G R) u))

theorem groundMiddleP_checked {h g a d e : V}
    (hh : IsFormula ℒₒᵣ h) (hg : IsFormula ℒₒᵣ g) (ha : IsFormula ℒₒᵣ a)
    (hd : Proof 0 d (neg ℒₒᵣ h ^⋎ (neg ℒₒᵣ g ^⋎ a))) (he : Proof 0 e g) :
    Proof 0 (groundMiddleP.eval ⟪h,g,a,d,e⟫) (neg ℒₒᵣ h ^⋎ a) := by
  let H := neg ℒₒᵣ h
  let G := neg ℒₒᵣ g
  let F := H ^⋎ a
  let S : V := {F}
  let R := insert H (insert a S)
  let u := unsealImpTwoP.eval ⟪h,g,a,d⟫
  have hu := unsealImpTwoP_checked hh hg ha hd
  have hs : IsFormulaSet ℒₒᵣ S := by simp [S,F,H,hh,ha]
  have hr : IsFormulaSet ℒₒᵣ R := by simp [R,H,hh,ha,hs]
  have h1 : SequentProof 0 (wkRule (insert g R) e) (insert g R) :=
    seq_weaken (by simp [hg,hr]) (by intro x hx; simp at hx; simp [hx]) he
  have h2 : SequentProof 0 (wkRule (insert G R) u) (insert G R) := by
    apply seq_weaken (by simp [G,hg,hr]) _ ⟨hu.1,(derivation_empty _).mpr hu.2⟩
    intro x hx
    simp [G,H,R] at hx ⊢
    tauto
  have hb := seq_cut hr h1 h2
  have hc : SequentProof 0 (orIntro S H a (cutRule R g (wkRule (insert g R) e)
      (wkRule (insert G R) u))) S := seq_or hs (by simp [S,F]) hb
  have eh : nativeNegProgram.eval h = neg ℒₒᵣ h := nativeNegCode_exact hh.isUFormula
  have eg : nativeNegProgram.eval g = neg ℒₒᵣ g := nativeNegCode_exact hg.isUFormula
  have ep : groundMiddleP.eval ⟪h,g,a,d,e⟫ =
    orIntro S H a (cutRule R g (wkRule (insert g R) e) (wkRule (insert G R) u)) := by
    simp [groundMiddleP,orP,cutP,wkP,bin,node,negP,qqOr,orIntro,cutRule,wkRule,
      eh,eg,F,H,G,S,R,u,singleton_eq_insert,emptyset_def]
  rw [ep]
  exact hc

/-- Replace an equality premise by a provably stronger guard in the
actual transport sequent, then seal the two antecedents. -/
def guardTransportP : Program :=
  let h := Program.fst .arg
  let g := Program.fst (.snd .arg)
  let t := Program.fst (.snd (.snd .arg))
  let a := Program.fst (.snd (.snd (.snd .arg)))
  let d := Program.fst (.snd (.snd (.snd (.snd .arg))))
  let e := Program.snd (.snd (.snd (.snd (.snd .arg))))
  let R := .ins (negP g) (.ins (negP h) (.ins a .zero))
  let L := impUse (.ins t R) g t d
  let J := wkP (.ins (negP t) R) e
  .call sealTransportP (.pair g (.pair h (.pair a (cutP R t L J))))

theorem guardTransportP_checked {h g t a d e : V}
    (hh : IsFormula ℒₒᵣ h) (hg : IsFormula ℒₒᵣ g) (ht : IsFormula ℒₒᵣ t)
    (ha : IsFormula ℒₒᵣ a) (hd : Proof 0 d (neg ℒₒᵣ g ^⋎ t))
    (he : ((𝗣𝗔 : ArithmeticTheory).DerivationOf e
      (insert (neg ℒₒᵣ t) (insert (neg ℒₒᵣ h) ({a}:V))))) :
    Proof 0 (guardTransportP.eval ⟪h,g,t,a,d,e⟫) (neg ℒₒᵣ h ^⋎ (neg ℒₒᵣ g ^⋎ a)) := by
  let R : V := insert (neg ℒₒᵣ g) (insert (neg ℒₒᵣ h) ({a}:V))
  let L := (impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))
    (.snd (.snd (.snd .arg)))).eval ⟪insert t R,g,t,d⟫
  let J := wkRule (insert (neg ℒₒᵣ t) R) e
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,hh,hg,ha]
  have hL : SequentProof 0 L (insert t R) :=
    impUse_ok (by simp [ht,hR]) hg ht (by simp [R]) (by simp) hd
  have hJ : SequentProof 0 J (insert (neg ℒₒᵣ t) R) := by
    apply seq_weaken (by simp [ht,hR]) _ ⟨he.1,(derivation_empty _).mpr he.2⟩
    intro x hx
    simp [R] at hx ⊢
    tauto
  have hc := seq_cut hR hL hJ
  have eg : nativeNegProgram.eval g = neg ℒₒᵣ g := nativeNegCode_exact hg.isUFormula
  have eh : nativeNegProgram.eval h = neg ℒₒᵣ h := nativeNegCode_exact hh.isUFormula
  have et : nativeNegProgram.eval t = neg ℒₒᵣ t := nativeNegCode_exact ht.isUFormula
  have ep : guardTransportP.eval ⟪h,g,t,a,d,e⟫ =
      sealTransportP.eval ⟪g,h,a,cutRule R t L J⟫ := by
    simp [guardTransportP,impUse,wkP,cutP,node,negP,eg,eh,et,L,J,R,wkRule,cutRule,
      singleton_eq_insert,emptyset_def]
  rw [ep]
  exact sealTransportP_checked hg hh ha hc.1 hc.2

end
end PropSnd.NumeralRule.NativeOpaqueCollapse
