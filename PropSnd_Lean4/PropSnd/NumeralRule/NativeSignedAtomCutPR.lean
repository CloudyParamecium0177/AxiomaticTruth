import PropSnd.NumeralRule.NativeContextMPPR
import PropSnd.NumeralRule.NativeEqualityTransportFoldPR

/-! The final genuine sequent cut for signed relation congruence. The
native proof of A→B can depend on h; A is introduced only by an initial
sequent with its literal complement, never as an extra PA axiom. -/
namespace PropSnd.NumeralRule.NativeSignedAtomCutPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeContextMPPR NativeEqualityTransportFoldPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

/-- Input is (guard, (guarded implication derivation, implication code)).
Output is an actual derivation of h,¬A,B. -/
def signedAtomCutP : Program :=
  let h := Program.fst .arg
  let s := Program.snd .arg
  let n := Program.fst (.snd (.minus (.snd s) .one))
  let A := .call nativeNegProgram n
  let Γ := Program.ins h (.ins n .zero)
  let ax := Program.plus (.pair (.ins A Γ) (.pair .zero A)) .one
  .fst (.call contextApplyP (.pair Γ (.pair s ax)))

theorem signedAtomCutP_primrec : Primrec (Native.run signedAtomCutP) := Native.run_primrec _

set_option maxHeartbeats 900000 in
theorem signedAtomCutP_checked {h a b d : V}
    (hh : IsFormula ℒₒᵣ h) (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b)
    (hd : PA.DerivationOf d (insert (neg ℒₒᵣ a ^⋎ b) ({h}:V))) :
    PA.DerivationOf (signedAtomCutP.eval ⟪h,d,neg ℒₒᵣ a ^⋎ b⟫) (transportContext h a b) := by
  let n := neg ℒₒᵣ a
  let Γ := insert h ({n}:V)
  let S := insert a Γ
  let ax := Bootstrapping.axL S a
  have hΓ : IsFormulaSet ℒₒᵣ Γ := by simp [Γ,n,ha,hh]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,ha,hΓ]
  have hax : PA.DerivationOf ax S :=
    ⟨by simp [ax],Theory.Derivation.axL hS (by simp [S]) (by simp [S,Γ,n])⟩
  have hsub : fstIdx d ⊆ insert (neg ℒₒᵣ a ^⋎ b) Γ := by
    rw [hd.1]
    intro x hx
    simp [Γ] at hx ⊢
    tauto
  have hsub' : fstIdx ax ⊆ insert a Γ := by rw [hax.1]
  have H := (contextApplyP_checked ha hb hΓ hd.2 hsub hax.2 hsub').2
  have eq : insert b Γ = transportContext h a b := by
    apply mem_ext
    intro x
    simp [transportContext,Γ,n]
    tauto
  rw [eq] at H
  have en : nativeNegProgram.eval n = a := by
    change nativeNegCode (neg ℒₒᵣ a) = a
    rw [nativeNegCode_exact ha.neg.isUFormula,ha.isUFormula.neg_neg]
  simpa [signedAtomCutP,qqOr,Γ,n,ax,S,en,axL,singleton_eq_insert,emptyset_def] using H

end
end PropSnd.NumeralRule.NativeSignedAtomCutPR
