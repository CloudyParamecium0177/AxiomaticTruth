import PropSnd.NumeralRule.NativeDeductiveTree

/-! At the successor, an inherited assertion reaches the new box by
previous D3 and previous-rank consequence. A fresh assertion gets a new
terminal witness; each value in its range comes from the old range via
the same two steps. No induction on truth is used. -/
namespace PropSnd.NumeralRule.NativeD3PR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeDeductive
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open Pat
def g (j p q : Nat) : Pat := .bin j q p false
def h (p q : Nat) : Pat := .bin 4 p q false

def consP : Pat := .full (.full (arr (h 1 0) (arr (pred 2 1) (pred 2 0))))
def priorP : Pat := .full (.full (arr (g 0 1 0) (arr (pred 2 1) (pred 2 0))))
def nextP : Pat := .full (.full (arr (g 1 1 0) (arr (nextPred 2 1) (nextPred 2 0))))
def inheritP : Pat := .someQ (.conj (g 0 2 0) (h 0 1))
-- Under u,k,v,n,m,q,p the arguments are m,k then k,u then u,v.
def pullP : Pat := .full (arr (rng 1 0)
  (.someQ (.someQ (.conj (rng 4 1) (.conj (g 0 1 0) (h 0 2))))))
def freshP : Pat := .full (arr (term 2 2 0) (.someQ (.conj (term 2 2 0) pullP)))
def transferP : Pat := .full (.full (arr (g 1 1 0) (.conj inheritP freshP)))

def d3Premises : List Pat := [consP.dual,priorP.dual,transferP.dual,nextP]

def d3Tree : Plan :=
  (.eigen 3 (.eigen 0 (.either 0 (.either 1 (.either 1 (.both 2 (.inst 11 1 (.inst 0 0 (.both 0 (.ax 0)
  (.either 0 (.eigen 0 (.either 0 (.inst 17 0 (.inst 0 1 (.both 0 (.ax 0)
  (.both 0 (.inst 22 2 (.inst 0 0 (.both 0 (.ax 0)
  (.both 0 (.ax 0)
  (.ax 0)))))
  (.ax 0)))))))))))
  (.eigen 0 (.either 0 (.inst 14 2 (.inst 0 1 (.both 0 (.ax 0)
  (.either 0 (.inst 1 0 (.both 0 (.ax 0)
  (.eigen 0 (.either 0 (.inst 15 0 (.both 0 (.ax 0)
  (.eigen 0 (.either 0 (.inst 6 0 (.both 0 (.ax 0)
  (.eigen 0 (.eigen 0 (.either 0 (.either 1 (.inst 35 0 (.inst 0 2 (.both 0 (.ax 0)
  (.both 0 (.inst 40 1 (.inst 0 0 (.both 0 (.ax 0)
  (.both 0 (.inst 32 1 (.both 0 (.ax 0)
  (.ax 0)))
  (.ax 0)))))
  (.ax 0)))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4600000 in
theorem d3_accept : d3Tree.accept d3Premises = true := by decide +kernel

theorem d3_valid (A : Sig V) :
    Valid [∼(out A consP),∼(out A priorP),∼(out A transferP),out A nextP] d3Tree := by
  simpa only [d3Premises,List.map_cons,List.map_nil,out,read_dual] using
    d3Tree.valid A d3Premises d3_accept

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private def consNeg (a b : Program) := Program.pair (.call nativeNegProgram a) b

/-- The program input is three pairs (proof,formula) for consequence,
inductive hypothesis and arithmetic, followed by the successor target. -/
def threeCut (tree : Plan) : Program :=
  let M := Program.fst .arg
  let I := Program.fst (.snd .arg)
  let C := Program.fst (.snd (.snd .arg))
  let T := Program.snd (.snd (.snd .arg))
  let s := Program.pair T .zero
  let t := consNeg (.snd C) s
  let u := consNeg (.snd I) t
  let v := consNeg (.snd M) u
  let h := Program.call (tree.code 4) v
  let x := Program.call discharge (.pair (.call (seqP 3) u) (.pair (.snd M) (.pair (.fst M) h)))
  let y := Program.call discharge (.pair (.call (seqP 2) t) (.pair (.snd I) (.pair (.fst I) x)))
  .call discharge (.pair (.call (seqP 1) s) (.pair (.snd C) (.pair (.fst C) y)))

theorem threeCut_primrec (tree : Plan) : Primrec (Native.run (threeCut tree)) := Native.run_primrec _

private theorem neg_exact (p : Form V) : nativeNegProgram.eval p.val = (∼p).val :=
  nativeNegCode_exact p.isSemiformula.isUFormula

attribute [local irreducible] discharge seqP nativeNegProgram in
theorem threeCut_checked {tree : Plan} {M I C T : Form V} {m i c : V}
    (h : Valid [∼M,∼I,∼C,T] tree)
    (hm : Proof 0 m M.val) (hi : Proof 0 i I.val) (hc : Proof 0 c C.val) :
    Proof 0 ((threeCut tree).eval ⟪⟪m,M.val⟫,⟪i,I.val⟫,⟪c,C.val⟫,T.val⟫) T.val := by
  let e := h.checked
  have a := discharge_ok (Γ:=[∼I,∼C,T]) hm e
  have b := discharge_ok (Γ:=[∼C,T]) hi a
  have d := discharge_ok (Γ:=[T]) hc b
  have h₁ : (seqP 1).eval ⟪T.val,(0:V)⟫ = seq [T] := seqP_ok [T]
  have h₂ : (seqP 2).eval ⟪(∼C).val,T.val,(0:V)⟫ = seq [∼C,T] := seqP_ok [∼C,T]
  have h₃ : (seqP 3).eval ⟪(∼I).val,(∼C).val,T.val,(0:V)⟫ =
      seq [∼I,∼C,T] := seqP_ok [∼I,∼C,T]
  rw [proof_empty]
  simp only [threeCut,consNeg,Program.eval_call,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_pair,Program.eval_zero,pi₁_pair,pi₂_pair,neg_exact,h₁,h₂,h₃]
  exact ⟨d.1.trans (singleton_eq_insert _).symm,d.2⟩


end
end PropSnd.NumeralRule.NativeD3PR
