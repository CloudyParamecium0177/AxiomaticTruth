import PropSnd.NumeralRule.NativeTermEqualityFoldPR
import PropSnd.NumeralRule.NativeSignedAtomCutPR

namespace PropSnd.NumeralRule.NativeBinaryAtomicTransportPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeArithmeticCongruencePR NativeTermEqualityFoldPR
open NativeVectorSubstitution NativeSignedAtomCutPR NativeEqualityTransportFoldPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Formula V ℒₒᵣ

inductive Sign where
  | eq | ne | lt | nlt

def Sign.kind : Sign → Kind
  | .eq => .eq | .ne => .ne | .lt => .lt | .nlt => .nlt

def Sign.formula (s : Sign) (x y : T V) : F V :=
  match s with
  | .eq => x ≐ y | .ne => x ≉ y | .lt => x <' y | .nlt => x ≮' y

theorem Sign.residual_exact (s : Sign) (a b c d : T V) :
    residual s.kind a b c d = (s.formula a c ➝ s.formula b d) := by cases s <;> rfl

/-- (guard, left environment, right environment, first/source term,
second/source term). Runs both actual term proof scans, specializes the
selected signed arithmetic relation theorem, and performs the final cut. -/
def binaryAtomTransportP (s : Sign) : Program :=
  let h := Program.fst .arg
  let l := Program.fst (.snd .arg)
  let r := Program.fst (.snd (.snd .arg))
  let x := Program.fst (.snd (.snd (.snd .arg)))
  let y := Program.snd (.snd (.snd (.snd .arg)))
  let eval := fun v t => Program.call substTermP (.pair v t)
  let termProof := fun t => Program.call termEqualityFoldP (.pair t (.pair h (.pair l r)))
  let args := Program.pair h (.pair (eval l x) (.pair (eval r x) (.pair (eval l y) (.pair (eval r y)
    (.pair (termProof x) (termProof y))))))
  .call signedAtomCutP (.pair h (.call (useCongruenceP s.kind) args))

theorem binaryAtomTransportP_primrec (s : Sign) : Primrec (Native.run (binaryAtomTransportP s)) :=
  Native.run_primrec _

set_option maxHeartbeats 1200000 in
theorem binaryAtomTransportP_checked (s : Sign) {n h l r x y : V}
    (hh : IsFormula ℒₒᵣ h) (hl : IsSemitermVec ℒₒᵣ n 0 l) (hr : IsSemitermVec ℒₒᵣ n 0 r)
    (hx : IsSemiterm ℒₒᵣ n x) (hy : IsSemiterm ℒₒᵣ n y)
    (hg : ∀ i<n, l.[i] = r.[i] ∨ h = neg ℒₒᵣ (qqEQ l.[i] r.[i])) :
    let Lx : T V := ⟨termSubst ℒₒᵣ l x,hl.termSubst hx⟩
    let Rx : T V := ⟨termSubst ℒₒᵣ r x,hr.termSubst hx⟩
    let Ly : T V := ⟨termSubst ℒₒᵣ l y,hl.termSubst hy⟩
    let Ry : T V := ⟨termSubst ℒₒᵣ r y,hr.termSubst hy⟩
    PA.DerivationOf ((binaryAtomTransportP s).eval ⟪h,l,r,x,y⟫)
      (transportContext h (s.formula Lx Ly).val (s.formula Rx Ry).val) := by
  let A : T V := ⟨termSubst ℒₒᵣ l x,hl.termSubst hx⟩
  let B : T V := ⟨termSubst ℒₒᵣ r x,hr.termSubst hx⟩
  let C : T V := ⟨termSubst ℒₒᵣ l y,hl.termSubst hy⟩
  let D : T V := ⟨termSubst ℒₒᵣ r y,hr.termSubst hy⟩
  let a := (s.formula A C).val
  let b := (s.formula B D).val
  let dx := termEqOut x h l r
  let dy := termEqOut y h l r
  let state := (useCongruenceP s.kind).eval ⟪h,A.val,B.val,C.val,D.val,dx,dy⟫
  have ha : IsFormula ℒₒᵣ a := (s.formula A C).isSemiformula_zero
  have hb : IsFormula ℒₒᵣ b := (s.formula B D).isSemiformula_zero
  have Hx := termEqualityFoldP_checked hx hh hl hr hg
  have Hy := termEqualityFoldP_checked hy hh hl hr hg
  have H := useCongruenceP_checked s.kind h dx dy A B C D hh Hx Hy
  rw [s.residual_exact] at H
  change π₂ state = neg ℒₒᵣ a ^⋎ b ∧ PA.DerivationOf (π₁ state) (insert (π₂ state) ({h}:V)) at H
  have H' := H.2
  rw [H.1] at H'
  have C₁ := signedAtomCutP_checked hh ha hb H'
  have e : (⟪π₁ state,neg ℒₒᵣ a ^⋎ b⟫ : V) = state := by rw [←H.1]; simp
  dsimp only
  change PA.DerivationOf ((binaryAtomTransportP s).eval ⟪h,l,r,x,y⟫) (transportContext h a b)
  have eLx : substTermP.eval ⟪l,x⟫ = A.val := substTermOut_exact l x hx.isUTerm
  have eRx : substTermP.eval ⟪r,x⟫ = B.val := substTermOut_exact r x hx.isUTerm
  have eLy : substTermP.eval ⟪l,y⟫ = C.val := substTermOut_exact l y hy.isUTerm
  have eRy : substTermP.eval ⟪r,y⟫ = D.val := substTermOut_exact r y hy.isUTerm
  have e₂ : (binaryAtomTransportP s).eval ⟪h,l,r,x,y⟫ = signedAtomCutP.eval ⟪h,state⟫ := by
    simp [binaryAtomTransportP,state,eLx,eRx,eLy,eRy,dx,dy,termEqOut]
  rw [e₂,←e]
  exact C₁

end
end PropSnd.NumeralRule.NativeBinaryAtomicTransportPR
