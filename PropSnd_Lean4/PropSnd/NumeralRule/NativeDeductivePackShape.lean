import PropSnd.NumeralRule.NativeDeductiveSeed
namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport
private theorem slots1 {n m : ℕ} (φ : Semisentence ℒₒᵣ 1) (a : ClosedSemiterm ℒₒᵣ n)
    (w : Bootstrapping.SemitermVec V ℒₒᵣ n m) :
    (⌜φ ⇜ ![a]⌝ : F V n).subst w =
      (⌜φ⌝ : F V 1).subst ![(⌜a⌝ : Tm V n).subst w] := by
  rw [quoteSubst,Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  congr 1
  funext i; fin_cases i; rfl

private theorem slots2 {n m : ℕ} (φ : Semisentence ℒₒᵣ 2) (a b : ClosedSemiterm ℒₒᵣ n)
    (w : Bootstrapping.SemitermVec V ℒₒᵣ n m) :
    (⌜φ ⇜ ![a,b]⌝ : F V n).subst w =
      (⌜φ⌝ : F V 2).subst ![(⌜a⌝ : Tm V n).subst w,(⌜b⌝ : Tm V n).subst w] := by
  rw [quoteSubst,Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  congr 1
  funext i; fin_cases i <;> rfl

private theorem slots3 {n m : ℕ} (φ : Semisentence ℒₒᵣ 3) (a b c : ClosedSemiterm ℒₒᵣ n)
    (w : Bootstrapping.SemitermVec V ℒₒᵣ n m) :
    (⌜φ ⇜ ![a,b,c]⌝ : F V n).subst w =
      (⌜φ⌝ : F V 3).subst ![(⌜a⌝ : Tm V n).subst w,(⌜b⌝ : Tm V n).subst w,(⌜c⌝ : Tm V n).subst w] := by
  rw [quoteSubst,Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  congr 1
  funext i; fin_cases i <;> rfl

def packTarget (K v : V) : Form V :=
  (⌜packCore⌝ : F V 3).subst ![nu (concat K v),nu v,nu K]

set_option maxHeartbeats 3000000 in
theorem pack_exact (i K v : V) : packTarget K v = Pat.out (sig i K v) Pat.pack := by
  simp only [packTarget,packCore,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,Bootstrapping.Semiformula.substs_imp,
    Bootstrapping.Semiformula.substs_all,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_and,slots1,slots2,slots3]
  simp [Pat.out,Pat.pack,Pat.guarded,Pat.forward,Pat.reverse,Pat.back,Pat.sent,Pat.term,
    Pat.impG,Pat.rng,Pat.read,Pat.read_arr,sig,Pat.up,iHole,tHole,
    Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q]
end
end PropSnd.NumeralRule.NativeDeductive

