import PropSnd.NumeralRule.NativeDeductiveLiteralBody
import PropSnd.NumeralRule.NativeDeductiveCheck

namespace PropSnd.NumeralRule.NativeD2Literal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NativeDeductive (Form F Valid Plan seqP seq stack discharge discharge_ok seqP_ok)
open NamedEncode WitnessVectorBase
open NativeProofNumeralSpecialize (SNum)

private def consNeg (a b : Program) := Program.pair (.call nativeNegProgram a) b

/-- Compile the two-input proof combination, with both of its inputs
carrying the proof and the actual PA conclusion, followed by the target. -/
def splice (plan : Plan) : Program :=
  let I := Program.fst .arg
  let C := Program.fst (.snd .arg)
  let T := Program.snd (.snd .arg)
  let s := Program.pair T .zero
  let t := consNeg (.snd C) s
  let u := consNeg (.snd I) t
  let h := Program.call (plan.code 3) u
  let y := Program.call discharge (.pair (.call (seqP 2) t) (.pair (.snd I) (.pair (.fst I) h)))
  .call discharge (.pair (.call (seqP 1) s) (.pair (.snd C) (.pair (.fst C) y)))

private theorem neg_exact (p : Form V) : nativeNegProgram.eval p.val = (∼p).val :=
  nativeNegCode_exact p.isSemiformula.isUFormula

attribute [local irreducible] discharge seqP nativeNegProgram in
theorem splice_checked {plan : Plan} {I C T : Form V} {i c : V}
    (h : Valid [∼I,∼C,T] plan)
    (hi : Proof 0 i I.val) (hc : Proof 0 c C.val) :
    Proof 0 (splice plan |>.eval ⟪⟪i,I.val⟫,⟪c,C.val⟫,T.val⟫) T.val := by
  have b := discharge_ok (Γ:=[∼C,T]) hi h.checked
  have d := discharge_ok (Γ:=[T]) hc b
  have h₁ : (seqP 1).eval ⟪T.val,(0:V)⟫ = seq [T] := seqP_ok [T]
  have h₂ : (seqP 2).eval ⟪(∼C).val,T.val,(0:V)⟫ = seq [∼C,T] := seqP_ok [∼C,T]
  rw [proof_empty]
  simp only [splice,consNeg,Program.eval_call,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_pair,Program.eval_zero,pi₁_pair,pi₂_pair,neg_exact,h₁,h₂]
  exact ⟨d.1.trans (singleton_eq_insert _).symm,d.2⟩

def inherited : Plan :=
  .either 2 (.either 1 (.either 1 (.both 2
    (.both 7 (.ax 0) (.both 0 (.ax 0) (.ax 0)))
    (.both 8 (.ax 0) (.both 0 (.ax 0) (.ax 0))))))

def conclude : Plan :=
  .either 2 (.either 1 (.both 4 (.ax 0) (.both 0 (.ax 0) (.both 7 (.ax 0) (.ax 0)))))

theorem inherited_valid (G P Q M N : Form V) :
    Valid [∼(G ➝ P ➝ Q),∼(G ➝ M ➝ N),G ➝ (P ⋎ M) ➝ (Q ⋎ N)] inherited := by
  unfold inherited
  simp [Bootstrapping.Semiformula.imp_def]
  refine Valid.either (p:=∼G) (q:=(∼P ⋏ ∼M) ⋎ (Q ⋎ N)) rfl ?_
  refine Valid.either (p:=∼P ⋏ ∼M) (q:=Q ⋎ N) rfl ?_
  refine Valid.either (p:=Q) (q:=N) rfl ?_
  refine Valid.both (p:=∼P) (q:=∼M) rfl ?_ ?_
  · refine Valid.both (p:=G) (q:=P ⋏ ∼Q) rfl ?_ ?_
    · exact Valid.ax (p:=G) rfl (by simp)
    · refine Valid.both (p:=P) (q:=∼Q) rfl ?_ ?_
      · exact Valid.ax (p:=P) rfl (by simp)
      · exact Valid.ax (p:=∼Q) rfl (by simp)
  · refine Valid.both (p:=G) (q:=M ⋏ ∼N) rfl ?_ ?_
    · exact Valid.ax (p:=G) rfl (by simp)
    · refine Valid.both (p:=M) (q:=∼N) rfl ?_ ?_
      · exact Valid.ax (p:=M) rfl (by simp)
      · exact Valid.ax (p:=∼N) rfl (by simp)

theorem conclude_valid (P T A Q : Form V) :
    Valid [∼(P ➝ T ➝ A),∼(A ➝ Q),T ➝ P ➝ Q] conclude := by
  unfold conclude
  simp [Bootstrapping.Semiformula.imp_def]
  refine Valid.either (p:=∼T) (q:=∼P ⋎ Q) rfl ?_
  refine Valid.either (p:=∼P) (q:=Q) rfl ?_
  refine Valid.both (p:=P) (q:=T ⋏ ∼A) rfl ?_ ?_
  · exact Valid.ax (p:=P) rfl (by simp)
  · refine Valid.both (p:=T) (q:=∼A) rfl ?_ ?_
    · exact Valid.ax (p:=T) rfl (by simp)
    · refine Valid.both (p:=A) (q:=∼Q) rfl ?_ ?_
      · exact Valid.ax (p:=A) rfl (by simp)
      · exact Valid.ax (p:=∼Q) rfl (by simp)

end
end PropSnd.NumeralRule.NativeD2Literal

