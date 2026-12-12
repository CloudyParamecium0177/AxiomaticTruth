import PropSnd.NumeralRule.NativeStepTerminalCompose
import PropSnd.NumeralRule.NativeContextMPPR
import PropSnd.NumeralRule.NativeSealTransportPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeContextMPPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1300000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
open private impUse from PropSnd.NumeralRule.NativeStepTerminalCompose
private def bop (tag : ℕ) (a b : Program) : Program :=
  .plus (.pair (.constant tag) (.pair a b)) .one
private def np (p : Program) : Program := .call nativeNegProgram p
private def freshNode (S : Program) (tag : ℕ) (c : Program) : Program :=
  .plus (.pair S (.pair (.constant tag) c)) .one
private def freshAx (S p : Program) : Program := freshNode S 0 p
private def freshAnd (S a b l r : Program) : Program :=
  freshNode S 2 (.pair a (.pair b (.pair l r)))

/-- Inherited-or-fresh conversion, with the actual arithmetic sent
guard. Input ⟪g,p,f,d⟫ where d proves g → (g ∧ p → f). -/
def orAbsorbFreshP : Program :=
  let g := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let f := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let B := bop 4 g p
  let I := bop 5 (np B) f
  let D := bop 5 p f
  let sing := .ins f .zero
  let S₀ := .ins (np p) (.ins (np g) sing)
  let I₀ := .ins I S₀
  let W := .ins B S₀
  let dI := impUse I₀ g I d
  let dB := freshAnd W g p (freshAx (.ins g W) g) (freshAx (.ins p W) p)
  let dF := .call contextMPP (.pair B (.pair f (.pair S₀ (.pair dI dB))))
  let S := .ins (np D) (.ins (np g) sing)
  let w := freshNode (.ins (np p) S) 6 dF
  let q := freshAx (.ins (np f) S) f
  let j := freshAnd S (np p) (np f) w q
  .call sealTransportP (.pair D (.pair g (.pair f j)))

theorem orAbsorbFreshP_primrec : Primrec (Native.run orAbsorbFreshP) := Native.run_primrec _

attribute [local irreducible] nativeNegProgram contextMPP sealTransportP in
theorem orAbsorbFreshP_checked {g p f d : V} (hg : IsFormula ℒₒᵣ g)
    (hp : IsFormula ℒₒᵣ p) (hf : IsFormula ℒₒᵣ f)
    (hd : Proof 0 d (neg ℒₒᵣ g ^⋎ neg ℒₒᵣ (g ^⋏ p) ^⋎ f)) :
    Proof 0 (orAbsorbFreshP.eval ⟪g,p,f,d⟫)
      (neg ℒₒᵣ g ^⋎ neg ℒₒᵣ (p ^⋎ f) ^⋎ f) := by
  let B := g ^⋏ p
  let I := neg ℒₒᵣ B ^⋎ f
  let D := p ^⋎ f
  let S₀ : V := insert (neg ℒₒᵣ p) (insert (neg ℒₒᵣ g) ({f}:V))
  let I₀ := insert I S₀
  let W := insert B S₀
  let use := impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))
  let dI := use.eval ⟪I₀,g,I,d⟫
  let l := axL (insert g W) g
  let r := axL (insert p W) p
  let dB := andIntro W g p l r
  let dF := contextMPP.eval ⟪B,f,S₀,dI,dB⟫
  let S : V := insert (neg ℒₒᵣ D) (insert (neg ℒₒᵣ g) ({f}:V))
  let w := wkRule (insert (neg ℒₒᵣ p) S) dF
  let q := axL (insert (neg ℒₒᵣ f) S) f
  let j := andIntro S (neg ℒₒᵣ p) (neg ℒₒᵣ f) w q
  have hB : IsFormula ℒₒᵣ B := by simp [B,hg,hp]
  have hI : IsFormula ℒₒᵣ I := by simp [I,hB,hf]
  have hD : IsFormula ℒₒᵣ D := by simp [D,hp,hf]
  have hS₀ : IsFormulaSet ℒₒᵣ S₀ := by simp [S₀,hg,hp,hf]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hD,hg,hf]
  have hW : IsFormulaSet ℒₒᵣ W := by simp [W,hB,hS₀]
  have hI₀ : IsFormulaSet ℒₒᵣ I₀ := by simp [I₀,hI,hS₀]
  have h₁ := impUse_ok (s:=I₀) hI₀ hg hI (by simp [I₀,S₀]) (by simp [I₀]) hd
  have hl : PA.DerivationOf l (insert g W) :=
    ⟨by simp [l],Theory.Derivation.axL (by simp [hg,hW]) (by simp) (by simp [W,S₀])⟩
  have hr : PA.DerivationOf r (insert p W) :=
    ⟨by simp [r],Theory.Derivation.axL (by simp [hp,hW]) (by simp) (by simp [W,S₀])⟩
  have h₂ : PA.DerivationOf dB W := ⟨by simp [dB],Theory.Derivation.andIntro (by simp [W,B]) hl hr⟩
  have h₃ : PA.DerivationOf dF S₀ := contextMPP_checked hB hf hS₀
    (by simp [S₀]) ((derivation_empty _).mp h₁.2) (by rw [h₁.1])
    h₂.2 (by rw [h₂.1])
  have hs : fstIdx dF ⊆ insert (neg ℒₒᵣ p) S := by
    rw [h₃.1]
    intro x hx
    simp [S₀,S] at hx ⊢
    tauto
  have hw : PA.DerivationOf w (insert (neg ℒₒᵣ p) S) :=
    ⟨by simp [w],Theory.Derivation.wkRule (by simp [hp,hS]) hs ⟨rfl,h₃.2⟩⟩
  have hq : PA.DerivationOf q (insert (neg ℒₒᵣ f) S) :=
    ⟨by simp [q],Theory.Derivation.axL (by simp [hf,hS]) (by simp [S]) (by simp)⟩
  have eD : neg ℒₒᵣ D = neg ℒₒᵣ p ^⋏ neg ℒₒᵣ f := neg_or hp.isUFormula hf.isUFormula
  have hj : PA.DerivationOf j S :=
    ⟨by simp [j],Theory.Derivation.andIntro (by simp [←eD,S]) hw hq⟩
  have out := sealTransportP_checked hD hg hf hj.1 ((derivation_empty _).mpr hj.2)
  have ng : nativeNegProgram.eval g = neg ℒₒᵣ g := nativeNegCode_exact hg.isUFormula
  have npv : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
  have nf : nativeNegProgram.eval f = neg ℒₒᵣ f := nativeNegCode_exact hf.isUFormula
  have nb : nativeNegProgram.eval (⟪4,⟪g,p⟫⟫+1) = neg ℒₒᵣ (⟪4,⟪g,p⟫⟫+1) :=
    nativeNegCode_exact hB.isUFormula
  have nd : nativeNegProgram.eval (⟪5,⟪p,f⟫⟫+1) = neg ℒₒᵣ (⟪5,⟪p,f⟫⟫+1) :=
    nativeNegCode_exact hD.isUFormula
  have eq : orAbsorbFreshP.eval ⟪g,p,f,d⟫ = sealTransportP.eval ⟪D,g,f,j⟫ := by
    simp [orAbsorbFreshP,bop,np,freshNode,freshAnd,freshAx,ng,npv,nf,nb,nd,
      B,I,D,S₀,I₀,W,use,dI,l,r,dB,dF,S,w,q,j,qqAnd,qqOr,impUse,axL,andIntro,wkRule,←emptyset_def]
  rw [eq]
  exact out

end
end PropSnd.NumeralRule.NativeJointTerminal

