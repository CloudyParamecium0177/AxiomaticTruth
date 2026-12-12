import PropSnd.NumeralRule.NativeJointTerminalPR
import PropSnd.NumeralRule.NativeJointProjectHypPR
import PropSnd.NumeralRule.NativeContextMPPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeContextMPPR PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FCT (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TCT (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private def qs : Nat → Program
  | 0 => .arg
  | n+1 => .snd (qs n)
private def qf (n : Nat) : Program := .fst (qs n)
private def use (Γ st argP : Program) : Program :=
  .call contextApplyP (.pair Γ (.pair st argP))
private def idProof (Γ p : Program) : Program :=
  .plus (.pair (.ins p Γ) (.pair .zero p)) .one

/-- Join the two actual inherited-or-fresh conversions' terminal clauses.
Inputs carry the raw charts and no proof of the conclusion. -/
def terminalJoinCtxP : Program :=
  let Γ := qf 0
  let K := qf 1
  let p := qf 2
  let q := qf 3
  let r := qf 4
  let m := qf 5
  let n := qf 6
  let G := qf 7
  let W₁ := qf 8
  let W₂ := qs 9
  let z := .call jointTerminalStateP (.pair n (.pair m (.pair r (.pair q (.pair p K)))))
  let project := fun w => Program.call (nativeJointProjectHypP [false]) (.pair Γ w)
  use Γ (use Γ (use Γ z (idProof Γ G)) (project W₁)) (project W₂)

private theorem advanceCase (Γ : V) (a b : FCT V 0) (st d : V)
    (hΓ : IsFormulaSet ℒₒᵣ Γ)
    (hst : π₂ st = (a ➝ b).val)
    (hL : PA.Derivation (π₁ st))
    (hLs : fstIdx (π₁ st) ⊆ insert (a ➝ b).val Γ)
    (hR : PA.DerivationOf d (insert a.val Γ)) :
    let out := contextApplyP.eval ⟪Γ,st,d⟫
    π₂ out = b.val ∧ PA.DerivationOf (π₁ out) (insert b.val Γ) := by
  have e : (⟪π₁ st,(a ➝ b).val⟫ : V) = st := by rw [←hst]; exact pair_unpair _
  have hm := contextApplyP_checked a.isSemiformula_zero b.isSemiformula_zero hΓ hL hLs hR.2
    (by rw [hR.1])
  exact e ▸ hm

attribute [local irreducible] jointTerminalStateP contextApplyP in
theorem terminalJoinCtxP_checked (K p q r m n : TCT V) (B₁ B₂ : FCT V 0) (Γ : V)
    (hΓ : IsFormulaSet ℒₒᵣ Γ)
    (hG : neg ℒₒᵣ (openVectorAndGraph r p q).val ∈ Γ)
    (hp : neg ℒₒᵣ (openTerminalAt K p m ⋏ B₁ : FCT V 0).val ∈ Γ)
    (hq : neg ℒₒᵣ (openTerminalAt K q n ⋏ B₂ : FCT V 0).val ∈ Γ) :
    let G := openVectorAndGraph r p q
    let W₁ := openTerminalAt K p m ⋏ B₁
    let W₂ := openTerminalAt K q n ⋏ B₂
    let st := terminalJoinCtxP.eval ⟪Γ,K.val,p.val,q.val,r.val,m.val,n.val,G.val,W₁.val,W₂.val⟫
    π₂ st = (openJointTerminal K r m n).val ∧ PA.DerivationOf (π₁ st) (insert (openJointTerminal K r m n).val Γ) := by
  intro G W₁ W₂
  let P := openTerminalAt K p m
  let Q := openTerminalAt K q n
  let X := openJointTerminal K r m n
  let A₂ := Q ➝ X
  let A₁ := P ➝ A₂
  let A₀ := G ➝ A₁
  let dG := axL (insert G.val Γ) G.val
  let dP := (nativeJointProjectHypP [false]).eval ⟪Γ,W₁.val⟫
  let dQ := (nativeJointProjectHypP [false]).eval ⟪Γ,W₂.val⟫
  have hg : PA.DerivationOf dG (insert G.val Γ) :=
    ⟨by simp [dG],Theory.Derivation.axL (by simp [hΓ,G.isSemiformula_zero]) (by simp) (by simp [G,hG])⟩
  have hP : PA.DerivationOf dP (insert P.val Γ) :=
    nativeJointProjectHypP_checked hΓ W₁.isSemiformula_zero hp
      (JointPath.left P.isSemiformula_zero B₁.isSemiformula_zero (.root _))
  have hQ : PA.DerivationOf dQ (insert Q.val Γ) :=
    nativeJointProjectHypP_checked hΓ W₂.isSemiformula_zero hq
      (JointPath.left Q.isSemiformula_zero B₂.isSemiformula_zero (.root _))
  let s₀ := jointTerminalStateP.eval ⟪n.val,m.val,r.val,q.val,p.val,K.val⟫
  let s₁ := contextApplyP.eval ⟪Γ,s₀,dG⟫
  let s₂ := contextApplyP.eval ⟪Γ,s₁,dP⟫
  have h₀ := jointTerminalStateP_checked K p q r m n
  change π₂ s₀ = A₀.val ∧ Proof 0 (π₁ s₀) (π₂ s₀) at h₀
  have hC : PA.Proof (π₁ s₀) A₀.val := (proof_empty _ _).mp (h₀.1 ▸ h₀.2)
  have hs : fstIdx (π₁ s₀) ⊆ insert A₀.val Γ := by
    rw [hC.1]
    intro x hx
    simp only [mem_singleton_iff] at hx
    subst x
    simp
  have e1 := advanceCase Γ G A₁ s₀ dG hΓ h₀.1 hC.2 hs hg
  have e2 := advanceCase Γ P A₂ s₁ dP hΓ e1.1 e1.2.2 (by rw [e1.2.1]) hP
  have e3 := advanceCase Γ Q X s₂ dQ hΓ e2.1 e2.2.2 (by rw [e2.2.1]) hQ
  simpa [terminalJoinCtxP,use,idProof,qf,qs,s₀,s₁,s₂,dG,dP,dQ,axL] using e3

end
end PropSnd.NumeralRule.NativeJointTerminal

