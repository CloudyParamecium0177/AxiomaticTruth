import PropSnd.NumeralRule.NativeJointProjectPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private def makeAx (S p : Program) : Program :=
  .plus (.pair (.ins p S) (.pair .zero p)) .one
private def leftQ (p : Program) : Program := .fst (.snd (.minus p .one))
private def rightQ (p : Program) : Program := .snd (.snd (.minus p .one))
private def useProj (right : Bool) (D : Program → Program) (S p : Program) : Program :=
  let a := leftQ p
  let b := rightQ p
  let q := if right then b else a
  let W := .ins q S
  .call (nativeJointProjectP right) (.pair W (.pair a (.pair b (D W))))

/-- A literal path in the nested conjunction used by the range lookup. -/
inductive JointPath : List Bool → V → V → Prop
  | root (p : V) : JointPath [] p p
  | left {path : List Bool} {a b q : V}
      (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b) (h : JointPath path a q) :
      JointPath (false::path) (a ^⋏ b) q
  | right {path : List Bool} {a b q : V}
      (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b) (h : JointPath path b q) :
      JointPath (true::path) (a ^⋏ b) q

private def projectRoute : List Bool → (Program → Program) → Program → Program → Program
  | [], D, S, _ => D S
  | dir::path, D, S, p =>
      let q := if dir then rightQ p else leftQ p
      projectRoute path (fun Γ => useProj dir D Γ p) S q

/-- Input ⟪Γ,p⟫, where ¬p is among the actual hypotheses. -/
def nativeJointProjectHypP (path : List Bool) : Program :=
  projectRoute path (fun Γ => makeAx Γ (.snd .arg)) (.fst .arg) (.snd .arg)

private theorem makeAx_eval (S p : Program) (x : V) :
    (makeAx S p).eval x = axL (insert (p.eval x) (S.eval x)) (p.eval x) := by
  simp [makeAx,axL]

private theorem projectRoute_checked {path : List Bool} {p q side : V}
    (hpath : JointPath path p q) (D : Program → Program) (S w : Program) (x : V)
    (hw : w.eval x = p) (hf : IsFormulaSet ℒₒᵣ (S.eval x))
    (hm : side ∈ S.eval x)
    (hD : ∀ Γ, IsFormulaSet ℒₒᵣ (Γ.eval x) → side ∈ Γ.eval x →
      PA.DerivationOf ((D Γ).eval x) (insert p (Γ.eval x))) :
    PA.DerivationOf ((projectRoute path D S w).eval x) (insert q (S.eval x)) := by
  induction hpath generalizing D S w with
  | root p =>
      exact hD S hf hm
  | @left path a b q ha hb _ ih =>
      have ea : (leftQ w).eval x = a := by simp [leftQ,hw,qqAnd]
      have eb : (rightQ w).eval x = b := by simp [rightQ,hw,qqAnd]
      apply ih (fun Γ => useProj false D Γ w) S (leftQ w) ea hf hm
      intro Γ hΓ hMem
      have hU : IsFormulaSet ℒₒᵣ (insert a (Γ.eval x)) := by simp [ha,hΓ]
      have htmp : IsFormulaSet ℒₒᵣ ((Program.ins (leftQ w) Γ).eval x) := by simpa [ea] using hU
      have ht := hD (Program.ins (leftQ w) Γ) htmp (by simp [hMem])
      simp only [Program.eval_ins,ea] at ht
      have h := nativeJointProjectP_checked false hU ha hb (by simp) ht
      change PA.DerivationOf ((useProj false D Γ w).eval x) (insert a (Γ.eval x))
      simp only [useProj,Bool.false_eq_true,if_false,Program.eval_call,Program.eval_pair,
        Program.eval_ins,ea,eb]
      exact h
  | @right path a b q ha hb _ ih =>
      have ea : (leftQ w).eval x = a := by simp [leftQ,hw,qqAnd]
      have eb : (rightQ w).eval x = b := by simp [rightQ,hw,qqAnd]
      apply ih (fun Γ => useProj true D Γ w) S (rightQ w) eb hf hm
      intro Γ hΓ hMem
      have hU : IsFormulaSet ℒₒᵣ (insert b (Γ.eval x)) := by simp [hb,hΓ]
      have htmp : IsFormulaSet ℒₒᵣ ((Program.ins (rightQ w) Γ).eval x) := by simpa [eb] using hU
      have ht := hD (Program.ins (rightQ w) Γ) htmp (by simp [hMem])
      simp only [Program.eval_ins,eb] at ht
      have h := nativeJointProjectP_checked true hU ha hb (by simp) ht
      change PA.DerivationOf ((useProj true D Γ w).eval x) (insert b (Γ.eval x))
      simp only [useProj,if_true,Program.eval_call,Program.eval_pair,Program.eval_ins,ea,eb]
      exact h

theorem nativeJointProjectHypP_checked {S p q : V} {path : List Bool}
    (hs : IsFormulaSet ℒₒᵣ S) (hp : IsFormula ℒₒᵣ p)
    (hm : neg ℒₒᵣ p ∈ S) (hpath : JointPath path p q) :
    PA.DerivationOf ((nativeJointProjectHypP path).eval ⟪S,p⟫) (insert q S) := by
  let x : V := ⟪S,p⟫
  have hx : (Program.fst .arg).eval x = S := by simp [x]
  have h0 : (Program.snd .arg).eval x = p := by simp [x]
  have hΓ : IsFormulaSet ℒₒᵣ ((Program.fst .arg).eval x) := by rw [hx]; exact hs
  have hm' : neg ℒₒᵣ p ∈ (Program.fst .arg).eval x := by rw [hx]; exact hm
  have hD (Γ : Program) (ht : IsFormulaSet ℒₒᵣ (Γ.eval x)) (hmem : neg ℒₒᵣ p ∈ Γ.eval x) :
      PA.DerivationOf ((makeAx Γ (.snd .arg)).eval x) (insert p (Γ.eval x)) := by
    rw [makeAx_eval,h0]
    exact ⟨by simp,Theory.Derivation.axL (by simp [hp,ht]) (by simp) (by simp [hmem])⟩
  have H := projectRoute_checked hpath (fun Γ => makeAx Γ (.snd .arg)) (.fst .arg) (.snd .arg) x h0 hΓ hm' hD
  rw [hx] at H
  exact H
end
end PropSnd.NumeralRule.NativeJointTerminal
