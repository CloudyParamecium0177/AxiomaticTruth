import PropSnd.NumeralRule.NativeDeductiveCore

namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

/-- Uniformly project either conjunct of an arbitrary internal PA theorem. -/
def project (rev : Bool) : Program :=
  let d := Program.fst .arg
  let f := Program.snd .arg
  let b := Program.snd (.minus f .one)
  let z := if rev then Program.snd b else Program.fst b
  let t := Program.pair z .zero
  let s := Program.pair (.call nativeNegProgram f) t
  let x := Program.call ((Plan.either 0 (.ax 3)).code 2) s
  .call discharge (.pair (.ins z .zero) (.pair f (.pair d x)))

private theorem validProject (rev : Bool) (a b : Form V) :
    Valid [∼(a ⋏ b), if rev then b else a] (.either 0 (.ax 3)) := by
  apply Valid.either (p:=∼a) (q:=∼b)
  · simp
  · apply Valid.ax (p:=if rev then b else a) rfl
    cases rev <;> simp

attribute [local irreducible] Plan.code nativeNegProgram discharge in
theorem project_checked (rev : Bool) (a b : Form V) {d : V}
    (h : Proof 0 d (a ⋏ b).val) :
    Proof 0 ((project rev).eval ⟪d,(a ⋏ b).val⟫) (if rev then b else a).val := by
  let z := if rev then b else a
  have hd := discharge_ok (Γ:=[z]) (p:=a ⋏ b) h (validProject rev a b).checked
  have hN : nativeNegProgram.eval (a ⋏ b).val = (∼(a ⋏ b)).val :=
    nativeNegCode_exact (a ⋏ b).isSemiformula.isUFormula
  have hB : π₂ ((a ⋏ b).val - 1) = ⟪a.val,b.val⟫ := by simp [qqAnd]
  have he : (project rev).eval ⟪d,(a ⋏ b).val⟫ =
      discharge.eval ⟪seq [z],(a ⋏ b).val,d,((Plan.either 0 (.ax 3)).code 2).eval
        (stack [∼(a ⋏ b),z])⟫ := by
    cases rev <;>
      simp only [project,Program.eval_call,Program.eval_fst,Program.eval_snd,Program.eval_arg,
        Program.eval_pair,Program.eval_ins,Program.eval_minus,Program.eval_one,Program.eval_zero,
        pi₁_pair,pi₂_pair,seq,stack,emptyset_def,hN,hB,z,Bool.false_eq_true,if_false,if_true]
  rw [he,proof_empty]
  exact ⟨hd.1.trans (singleton_eq_insert _).symm,hd.2⟩
end
end PropSnd.NumeralRule.NativeDeductive

