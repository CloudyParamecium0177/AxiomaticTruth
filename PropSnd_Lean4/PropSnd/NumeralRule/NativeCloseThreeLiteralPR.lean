import PropSnd.NumeralRule.NativeUniversalIntroPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev FC (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
private def stripAllP (a : Program) : Program := .snd (.minus a .one)
private def introP (a d : Program) : Program := .call nativeAllIntroP (.pair a d)

/-- Recover each matrix directly from the preceding actual eigenvariable opening.
There are no syntax witnesses among the inputs, only the target and the proof. -/
def closeThreeLiteralP : Program :=
  let R := stripAllP (.fst .arg)
  let Q := stripAllP (.call freeP R)
  let P := stripAllP (.call freeP Q)
  introP R (introP Q (introP P (.snd .arg)))

theorem closeThreeLiteralP_primrec : Primrec (Native.run closeThreeLiteralP) := Native.run_primrec _

attribute [local irreducible] freeP nativeAllIntroP in
theorem closeThreeLiteralP_checked (A : FC V 3) (hA : A.shift = A) (d : V)
    (hd : Proof 0 d (A.subst ![&'0,&'1,&'2] : FC V 0).val) :
    Proof 0 (closeThreeLiteralP.eval ⟪(∀' ∀' ∀' A : FC V 0).val,d⟫)
      (∀' ∀' ∀' A : FC V 0).val := by
  let x₀ : Bootstrapping.Term V ℒₒᵣ := &'0
  let x₁ : Bootstrapping.Term V ℒₒᵣ := &'1
  let P : FC V 1 := A.subst ![#'0,x₀.bShift,x₁.bShift]
  let Q : FC V 1 := (∀' A).subst ![#'0,x₀.bShift]
  let R : FC V 1 := ∀' ∀' A
  have hP : P.free = A.subst ![&'0,&'1,&'2] := by
    simp [P,x₀,x₁,Bootstrapping.Semiformula.free,
      Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
      hA,one_add_one_eq_two]
  have hQ : Q.free = ∀' P := by
    simp [Q,P,x₀,x₁,Bootstrapping.Semiformula.free,
      Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
      Bootstrapping.SemitermVec.q,hA]
  have hR : R.free = ∀' Q := by
    simp [R,Q,x₀,Bootstrapping.Semiformula.free,Bootstrapping.SemitermVec.q,hA]
  have hp : Proof 0 d (free ℒₒᵣ P.val) := by change Proof 0 d P.free.val; rw [hP]; exact hd
  let dp := nativeAllIntroP.eval ⟪P.val,d⟫
  have hq : Proof 0 dp (free ℒₒᵣ Q.val) := by
    change Proof 0 dp Q.free.val
    rw [hQ]
    exact nativeAllIntroP_ok P.isSemiformula_one hp
  let dq := nativeAllIntroP.eval ⟪Q.val,dp⟫
  have hr : Proof 0 dq (free ℒₒᵣ R.val) := by
    change Proof 0 dq R.free.val
    rw [hR]
    exact nativeAllIntroP_ok Q.isSemiformula_one hq
  let x : V := ⟪(∀' R : FC V 0).val,d⟫
  have strip (p : Program) (M : FC V 1) (h : p.eval x = (∀' M : FC V 0).val) :
      (stripAllP p).eval x = M.val := by
    simp only [stripAllP,Program.eval_snd,Program.eval_minus,Program.eval_one,h]
    change π₂ ((⟪6,M.val⟫+1)-1) = M.val
    simp
  have er := strip (.fst .arg) R (by simp [x])
  have eqs : (.call freeP (stripAllP (.fst .arg)) : Program).eval x = (∀' Q : FC V 0).val := by
    rw [Program.eval_call,er,freeP_exact R.isSemiformula_one]
    exact congrArg (fun f : FC V 0 => f.val) hR
  have eq := strip (.call freeP (stripAllP (.fst .arg))) Q eqs
  have eps : (.call freeP (stripAllP (.call freeP (stripAllP (.fst .arg)))) : Program).eval x =
      (∀' P : FC V 0).val := by
    rw [Program.eval_call,eq,freeP_exact Q.isSemiformula_one]
    exact congrArg (fun f : FC V 0 => f.val) hQ
  have ep := strip _ P eps
  change Proof 0 (closeThreeLiteralP.eval x) (^∀ R.val)
  have e : closeThreeLiteralP.eval x = nativeAllIntroP.eval ⟪R.val,dq⟫ := by
    simp only [closeThreeLiteralP,introP,Program.eval_call,Program.eval_pair,er,eq,ep,
      Program.eval_snd,Program.eval_arg,x,pi₂_pair,dp,dq]
  rw [e]
  exact nativeAllIntroP_ok R.isSemiformula_one hr

def openThreeLiteralP : Program :=
  let R := stripAllP .arg
  let Q := stripAllP (.call freeP R)
  let P := stripAllP (.call freeP Q)
  .call freeP P

attribute [local irreducible] freeP in
theorem openThreeLiteralP_exact (A : FC V 3) (hA : A.shift = A) :
    openThreeLiteralP.eval (∀' ∀' ∀' A : FC V 0).val = (A.subst ![&'0,&'1,&'2] : FC V 0).val := by
  let x₀ : Bootstrapping.Term V ℒₒᵣ := &'0
  let x₁ : Bootstrapping.Term V ℒₒᵣ := &'1
  let P : FC V 1 := A.subst ![#'0,x₀.bShift,x₁.bShift]
  let Q : FC V 1 := (∀' A).subst ![#'0,x₀.bShift]
  let R : FC V 1 := ∀' ∀' A
  have hP : P.free = A.subst ![&'0,&'1,&'2] := by
    simp [P,x₀,x₁,Bootstrapping.Semiformula.free,
      Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
      hA,one_add_one_eq_two]
  have hQ : Q.free = ∀' P := by
    simp [Q,P,x₀,x₁,Bootstrapping.Semiformula.free,
      Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
      Bootstrapping.SemitermVec.q,hA]
  have hR : R.free = ∀' Q := by
    simp [R,Q,x₀,Bootstrapping.Semiformula.free,Bootstrapping.SemitermVec.q,hA]
  let x : V := (∀' R : FC V 0).val
  have strip (p : Program) (M : FC V 1) (h : p.eval x = (∀' M : FC V 0).val) :
      (stripAllP p).eval x = M.val := by
    simp only [stripAllP,Program.eval_snd,Program.eval_minus,Program.eval_one,h]
    change π₂ ((⟪6,M.val⟫+1)-1) = M.val
    simp
  have er := strip .arg R (by rfl)
  have eqs : (.call freeP (stripAllP .arg) : Program).eval x = (∀' Q : FC V 0).val := by
    rw [Program.eval_call,er,freeP_exact R.isSemiformula_one]
    exact congrArg (fun f : FC V 0 => f.val) hR
  have eq := strip (.call freeP (stripAllP .arg)) Q eqs
  have eps : (.call freeP (stripAllP (.call freeP (stripAllP .arg))) : Program).eval x =
      (∀' P : FC V 0).val := by
    rw [Program.eval_call,eq,freeP_exact Q.isSemiformula_one]
    exact congrArg (fun f : FC V 0 => f.val) hQ
  have ep := strip _ P eps
  change openThreeLiteralP.eval x = _
  simp only [openThreeLiteralP,Program.eval_call,ep,freeP_exact P.isSemiformula_one]
  exact congrArg (fun f : FC V 0 => f.val) hP

end
end PropSnd.NumeralRule.NativeJointTerminal
