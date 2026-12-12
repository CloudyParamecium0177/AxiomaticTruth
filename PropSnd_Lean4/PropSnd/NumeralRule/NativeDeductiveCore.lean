import PropSnd.NumeralRule.NativeDeductiveTree

namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open Pat
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private def consNeg (a b : Program) := Program.pair (.call nativeNegProgram a) b

/-- The program input is three pairs (proof,formula) for monotonicity,
inductive hypothesis and arithmetic, followed by the successor target. -/
def core : Program :=
  let M := Program.fst .arg
  let I := Program.fst (.snd .arg)
  let C := Program.fst (.snd (.snd .arg))
  let T := Program.snd (.snd (.snd .arg))
  let s := Program.pair T .zero
  let t := consNeg (.snd C) s
  let u := consNeg (.snd I) t
  let v := consNeg (.snd M) u
  let h := Program.call (stepTree.code 4) v
  let x := Program.call discharge (.pair (.call (seqP 3) u) (.pair (.snd M) (.pair (.fst M) h)))
  let y := Program.call discharge (.pair (.call (seqP 2) t) (.pair (.snd I) (.pair (.fst I) x)))
  .call discharge (.pair (.call (seqP 1) s) (.pair (.snd C) (.pair (.fst C) y)))

theorem core_primrec : Primrec (Native.run core) := Native.run_primrec _

private theorem neg_exact (p : Form V) : nativeNegProgram.eval p.val = (∼p).val :=
  nativeNegCode_exact p.isSemiformula.isUFormula

attribute [local irreducible] stepTree discharge seqP nativeNegProgram in
theorem core_checked {M I C T : Form V} {m i c : V}
    (h : Valid [∼M,∼I,∼C,T] stepTree)
    (hm : Proof 0 m M.val) (hi : Proof 0 i I.val) (hc : Proof 0 c C.val) :
    Proof 0 (core.eval ⟪⟪m,M.val⟫,⟪i,I.val⟫,⟪c,C.val⟫,T.val⟫) T.val := by
  let e := h.checked
  have a := discharge_ok (Γ:=[∼I,∼C,T]) hm e
  have b := discharge_ok (Γ:=[∼C,T]) hi a
  have d := discharge_ok (Γ:=[T]) hc b
  have h₁ : (seqP 1).eval ⟪T.val,(0:V)⟫ = seq [T] := seqP_ok [T]
  have h₂ : (seqP 2).eval ⟪(∼C).val,T.val,(0:V)⟫ = seq [∼C,T] := seqP_ok [∼C,T]
  have h₃ : (seqP 3).eval ⟪(∼I).val,(∼C).val,T.val,(0:V)⟫ =
      seq [∼I,∼C,T] := seqP_ok [∼I,∼C,T]
  rw [proof_empty]
  simp only [core,consNeg,Program.eval_call,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_pair,Program.eval_zero,pi₁_pair,pi₂_pair,neg_exact,h₁,h₂,h₃]
  exact ⟨d.1.trans (singleton_eq_insert _).symm,d.2⟩

theorem core_instance (A : Sig V) {m i c : V}
    (hm : Proof 0 m (out A mono).val) (hi : Proof 0 i (out A old).val)
    (hc : Proof 0 c (out A pack).val) :
    Proof 0 (core.eval ⟪⟪m,(out A mono).val⟫,⟪i,(out A old).val⟫,⟪c,(out A pack).val⟫,
          (out A next).val⟫) (out A next).val :=
  core_checked (step_valid A) hm hi hc
end
end PropSnd.NumeralRule.NativeDeductive

