import PropSnd.NumeralRule.NativeEqualityTransportMapsPR

namespace PropSnd.NumeralRule.NativeEqualityTransportMapsPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeEqualityTransportFoldPR NativeEqualityTransportCoordinates
open scoped LO.FirstOrder.Arithmetic
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def lsel : Program := .fst .arg
private def rsel : Program := .fst (.snd .arg)
private def hsel : Program := .snd (.snd .arg)

/-- Root input is the native matrix and its two literal terms, followed
by the actual negative equality code. Atomic certificates use that same
dynamic input, not a standard code constant. -/
def equalityTransportP (F : Program) : Program :=
  .call (transportFoldP (mapAtP lsel) (mapAtP rsel) (shiftGuardP hsel) F)
    (.pair (.fst .arg) (.pair (.fst .arg) (.pair .zero (.snd .arg))))

theorem equalityTransportP_primrec (F : Program) :
    Primrec (Native.run (equalityTransportP F)) := Native.run_primrec _

/-- The only remaining compiler premise: produce checked atomic
certificates in the actual shifted environment at internal depths. -/
def AtomicTransport (F : Program) (A t u h : V) : Prop :=
  ∀ a d : V, a+d ≤ A → IsSemiformula ℒₒᵣ (d+1) a → π₁ (a-1) < 4 →
    (𝗣𝗔 : ArithmeticTheory).DerivationOf (atNode F a d ⟪t,u,h⟫)
      (transportContext ((shiftGuardP hsel).eval ⟪d,⟪t,u,h⟫⟫)
        (atNode (mapAtP lsel) a d ⟪t,u,h⟫) (atNode (mapAtP rsel) a d ⟪t,u,h⟫))

open private guard_exact from PropSnd.NumeralRule.NativeEqualityTransportMapsPR in
set_option maxHeartbeats 1100000 in
theorem equalityTransportP_checked (F : Program) {A t u h : V}
    (hA : IsSemiformula ℒₒᵣ 1 A) (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u)
    (hh : IsFormula ℒₒᵣ h) (atomic : AtomicTransport F A t u h) :
    (𝗣𝗔 : ArithmeticTheory).DerivationOf ((equalityTransportP F).eval ⟪A,t,u,h⟫)
      (transportContext h (substs1 ℒₒᵣ t A) (substs1 ℒₒᵣ u A)) := by
  let X : V := ⟪t,u,h⟫
  have hL : IsTerm ℒₒᵣ (lsel.eval X) := by simpa [lsel,X] using ht
  have hR : IsTerm ℒₒᵣ (rsel.eval X) := by simpa [rsel,X] using hu
  have hH : IsFormula ℒₒᵣ (hsel.eval X) := by simpa [hsel,X] using hh
  have C := dynamicCoordinates lsel rsel hsel F A X hL hR hH atomic
  have G := transportFoldP_checked C A 0 (by simpa using hA) (by simp)
  have eL := mapAtP_exact lsel (a:=A) (d:=(0:V)) hL (by simpa using hA)
  have eR := mapAtP_exact rsel (a:=A) (d:=(0:V)) hR (by simpa using hA)
  have eg : (shiftGuardP hsel).eval ⟪(0:V),X⟫ = h := by
    rw [guard_exact]
    simp [depthFormula_zero,hsel,X]
  rw [eg,eL,eR,depthFormula_zero,depthVec_zero,depthVec_zero] at G
  simpa [equalityTransportP,lsel,rsel,X,substs1] using G

end
end PropSnd.NumeralRule.NativeEqualityTransportMapsPR
