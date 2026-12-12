import PropSnd.NumeralRule.NativeJointFinishAtPR
import PropSnd.NumeralRule.NativeJointTerminalAtPR
import PropSnd.NumeralRule.NativeVacuousFreshAtPR
import PropSnd.NumeralRule.NativeCloseFreshJointScopesPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeFixedNormalize NativeOpenRankMono
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
open PositiveHistory WitnessVectorBase NativeInheritedArithmetic JointChart

attribute [local irreducible] terminalChartP terminalAtP inputAtP finishAtP freshBodyP underP closeFreshJointScopesP shiftTermP freeP
private def terminalDataP (K p q r : Program) : Program :=
  let twice := fun t => Program.call shiftTermP (.call shiftTermP t)
  .pair K (.pair (twice p) (.pair (twice q) (.pair (twice r) (.pair (vP 1) (vP 0)))))

private theorem terminalDataP_exact (x : V) (k a b c : Program) (K : V) (p q r : T V)
    (ek : k.eval x = K) (ea : a.eval x = p.val) (eb : b.eval x = q.val) (ec : c.eval x = r.val) :
    (terminalDataP k a b c).eval x = ⟪K,p.shift.shift.val,q.shift.shift.val,r.shift.shift.val,
      (&'1 : T V).val,(&'0 : T V).val⟫ := by
  simp only [terminalDataP,Program.eval_pair,Program.eval_call,ek,ea,eb,ec,shTerm,vP_exact,
    Nat.cast_one,Nat.cast_zero]

/-- Input i,K,S,p,q,r,d.  The P,Q and joint witnesses are introduced
under three literal shifts, and closed in the opposite order. -/
def jointThreeP : Program :=
  let i := atP 0
  let K := atP 1
  let S := atP 2
  let p := atP 3
  let q := atP 4
  let r := atP 5
  let d := tl 6
  let sh := fun t => Program.call shiftTermP t
  let tr := fun t => sh (sh (sh t))
  let q1 := sh q
  let P := Program.call freshBodyP (.pair i (.pair K p))
  let Q := Program.call freshBodyP (.pair i (.pair K q1))
  let data := terminalDataP K p q r
  let H := Program.snd (.call terminalChartP data)
  let S₁ := Program.call underP (.pair S P)
  let S₂ := Program.call underP (.pair S₁ Q)
  let S₃ := Program.call underP (.pair S₂ H)
  let dP := Program.call inputAtP (.pair S (.pair i (.pair K p)))
  let dQ := Program.call inputAtP (.pair S₁ (.pair i (.pair K q1)))
  let dH := Program.call terminalAtP (.pair i (.pair S₂ data))
  let dF := Program.call finishAtP (.pair i (.pair K (.pair S₃ (.pair (tr p) (.pair (tr q)
    (.pair (tr r) (.pair (sh (vP 1)) (.pair (sh (vP 0)) (.pair (vP 0) (.pair (.call freeP H) d))))))))))
  .call closeFreshJointScopesP (.pair S (.pair P (.pair Q (.pair H (.pair dP (.pair dQ (.pair dH dF)))))))

theorem jointThreeP_primrec : Primrec (Native.run jointThreeP) := Native.run_primrec _

private def pay (i K : V) (p m : T V) : F V 0 :=
  openTerminalAt (SNum K) p m ⋏ (∀' d3RangeQueryBody i K m)

open private d3FreshBody_shift d3FreshBody_instance sNum_shift from PropSnd.NumeralRule.PositiveHistoryD3FreshNative
open private openSentGuard_shift from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof

private theorem pay_shift (i K : V) (p m : T V) :
    (pay i K p m).shift = pay i K p.shift m.shift := by
  simp only [pay,Bootstrapping.Semiformula.shift_and,Bootstrapping.Semiformula.shift_all,
    d3RangeQueryBody_shift,openTerminalAt_shift,sNum_shift]

private theorem pay_here (S i K : V) (p : T V) :
    neg ℒₒᵣ (pay i K p.shift (&'0)).val ∈ under S (d3FreshBody i K p) := by
  have e : (d3FreshBody i K p).free = pay i K p.shift (&'0) := by
    simp only [Bootstrapping.Semiformula.free,d3FreshBody_shift,d3FreshBody_instance,pay]
  rw [← e]
  exact under_here _

private theorem fresh_shift (i K : V) (p : T V) :
    (d3FreshBranch i K p).shift = d3FreshBranch i K p.shift := by
  simp only [d3FreshBranch,Bootstrapping.Semiformula.shift_ex,d3FreshBody_shift]

set_option maxHeartbeats 3000000 in
theorem jointThreeP_checked (i K : V) (p q r : T V) (S d : V)
    (hS : IsFormulaSet ℒₒᵣ S) (hF : (d3FreshBranch i K r).val ∈ S)
    (hG : neg ℒₒᵣ (openVectorAndGraph r p q).val ∈ S)
    (hSp : neg ℒₒᵣ (openSentGuard p).val ∈ S)
    (hSq : neg ℒₒᵣ (openSentGuard q).val ∈ S)
    (hAp : neg ℒₒᵣ (d3RankPred (i+1) K p).val ∈ S)
    (hAq : neg ℒₒᵣ (d3RankPred (i+1) K q).val ∈ S)
    (hd : Proof 0 d (openRankAnd i K).val) :
    PA.DerivationOf (jointThreeP.eval ⟪i,K,S,p.val,q.val,r.val,d⟫) S := by
  let P := d3FreshBody i K p
  let Q := d3FreshBody i K q.shift
  let m : T V := &'1
  let n : T V := &'0
  let H := openJointTerminalBody (SNum K) r.shift.shift m n
  let S₁ := under S P
  let S₂ := under S₁ Q
  let S₃ := under S₂ H
  have h₁ := under_legal hS P
  have h₂ := under_legal h₁ Q
  have h₃ := under_legal h₂ H
  have hP := inputAtP_checked i K p S hS hSp hAp
  have sg := under_neg P (openSentGuard q) hSq
  have aq := under_neg P (d3RankPred (i+1) K q) hAq
  rw [openSentGuard_shift] at sg
  rw [d3RankPred_shift] at aq
  have hQ := inputAtP_checked i K q.shift S₁ h₁ sg aq
  have gp := under_neg P (openVectorAndGraph r p q) hG
  have gq := under_neg Q _ gp
  rw [openVectorAndGraph_shift,openVectorAndGraph_shift] at gq
  have hWp : neg ℒₒᵣ (pay i K p.shift.shift m).val ∈ S₂ := by
    have hp := under_neg Q _ (pay_here S i K p)
    rw [pay_shift] at hp
    simpa [m] using hp
  have hWq : neg ℒₒᵣ (pay i K q.shift.shift n).val ∈ S₂ := pay_here S₁ i K q.shift
  have hH := terminalAtP_checked i K p.shift.shift q.shift.shift r.shift.shift m n S₂ h₂ gq hWp hWq
  have hf := under_lift H _ (under_lift Q _ (under_lift P (d3FreshBranch i K r) hF))
  rw [fresh_shift,fresh_shift,fresh_shift] at hf
  have hp3 := under_neg H (pay i K p.shift.shift m) hWp
  have hq3 := under_neg H (pay i K q.shift.shift n) hWq
  rw [pay_shift] at hp3 hq3
  have eH : H.free = openVectorAndGraph (&'0) m.shift n.shift ⋏ openMatrixTest m.shift ⋏
      openMatrixTest n.shift ⋏ openTerminalAt (SNum K) r.shift.shift.shift (&'0) := by
    simp only [H,openJointTerminalBody_free,sNum_shift]
  have hw := under_here (S:=S₂) H
  rw [eH] at hw
  have hFinal := finishAtP_checked i K p.shift.shift.shift q.shift.shift.shift r.shift.shift.shift
    m.shift n.shift (&'0) S₃ d h₃ hf hw hp3 hq3 hd
  rw [← eH] at hFinal
  have data := terminalDataP_exact (⟪i,K,S,p.val,q.val,r.val,d⟫ : V) (atP 1) (atP 3) (atP 4)
    (atP 5) K p q r (by simp [atP,tl]) (by simp [atP,tl]) (by simp [atP,tl]) (by simp [atP,tl])
  simp only [jointThreeP,Program.eval_call,Program.eval_pair,Program.eval_snd,data]
  simp only [atP,tl,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,
    shTerm,freshBodyP_exact,terminalChartP_exact,underP_exact hS,
    vP_exact,Nat.cast_zero,Nat.cast_one,openP_exact]
  rw [underP_exact h₁ Q,underP_exact h₂ H]
  exact closeFreshJointScopesP_checked i K p q r S _ _ _ _ hS hP hQ hH hFinal

end
end PropSnd.NumeralRule.NativeJointTerminal

