import PropSnd.NumeralRule.NativeNegativeTree

namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open NativeDeductive (F Form name Plan Valid seqP seq discharge discharge_ok seqP_ok)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1400000

private def consNeg (a b : Program) := Program.pair (.call nativeNegProgram a) b
private def cut (k : Nat) (Γ state d : Program) : Program :=
  .call discharge (.pair (.call (seqP k) Γ) (.pair (.snd state) (.pair (.fst state) d)))

/-- Input: five pairs (derivation, formula) for persistence, the old
universal lift, the arithmetic coefficient, conjunction, and consequence.
The last field is the new universal lift. -/
def core : Program :=
  let M := Program.fst .arg
  let I := Program.fst (.snd .arg)
  let C := Program.fst (.snd (.snd .arg))
  let J := Program.fst (.snd (.snd (.snd .arg)))
  let L := Program.fst (.snd (.snd (.snd (.snd .arg))))
  let T := Program.snd (.snd (.snd (.snd (.snd .arg))))
  let s := Program.pair T .zero
  let t := consNeg (.snd L) s
  let u := consNeg (.snd J) t
  let v := consNeg (.snd C) u
  let w := consNeg (.snd I) v
  let x := consNeg (.snd M) w
  let h := Program.call (Pat.tree.code 6) x
  cut 1 s L (cut 2 t J (cut 3 u C (cut 4 v I (cut 5 w M h))))

theorem core_primrec : Primrec (Native.run core) := Native.run_primrec _

private theorem neg_exact (p : Form V) : nativeNegProgram.eval p.val = (∼p).val :=
  nativeNegCode_exact p.isSemiformula.isUFormula

attribute [local irreducible] Pat.tree discharge seqP nativeNegProgram in
theorem core_checked {M I C J L T : Form V} {m i c j l : V}
    (h : Valid [∼M,∼I,∼C,∼J,∼L,T] Pat.tree)
    (hm : Proof 0 m M.val) (hi : Proof 0 i I.val) (hc : Proof 0 c C.val)
    (hj : Proof 0 j J.val) (hl : Proof 0 l L.val) :
    Proof 0 (core.eval ⟪⟪m,M.val⟫,⟪i,I.val⟫,⟪c,C.val⟫,⟪j,J.val⟫,⟪l,L.val⟫,T.val⟫) T.val := by
  let e := h.checked
  have a := discharge_ok (Γ:=[∼I,∼C,∼J,∼L,T]) hm e
  have b := discharge_ok (Γ:=[∼C,∼J,∼L,T]) hi a
  have f := discharge_ok (Γ:=[∼J,∼L,T]) hc b
  have g := discharge_ok (Γ:=[∼L,T]) hj f
  have d := discharge_ok (Γ:=[T]) hl g
  have h₁ : (seqP 1).eval ⟪T.val,(0:V)⟫ = seq [T] := seqP_ok [T]
  have h₂ : (seqP 2).eval ⟪(∼L).val,T.val,(0:V)⟫ = seq [∼L,T] := seqP_ok [∼L,T]
  have h₃ : (seqP 3).eval ⟪(∼J).val,(∼L).val,T.val,(0:V)⟫ =
      seq [∼J,∼L,T] := seqP_ok [∼J,∼L,T]
  have h₄ : (seqP 4).eval ⟪(∼C).val,(∼J).val,(∼L).val,T.val,(0:V)⟫ =
      seq [∼C,∼J,∼L,T] := seqP_ok [∼C,∼J,∼L,T]
  have h₅ : (seqP 5).eval ⟪(∼I).val,(∼C).val,(∼J).val,(∼L).val,T.val,(0:V)⟫ =
      seq [∼I,∼C,∼J,∼L,T] := seqP_ok [∼I,∼C,∼J,∼L,T]
  rw [proof_empty]
  simp only [core,cut,consNeg,Program.eval_call,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_pair,Program.eval_zero,pi₁_pair,pi₂_pair,neg_exact,h₁,h₂,h₃,h₄,h₅]
  exact ⟨d.1.trans (singleton_eq_insert _).symm,d.2⟩

end
end PropSnd.NumeralRule.NativeNegative
