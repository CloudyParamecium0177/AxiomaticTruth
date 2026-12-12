
import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeProofTermSpecialize

namespace PropSnd.NumeralRule.NativeDeductionMonoSpecialize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
private def call2 (P a b : Program) := Program.call P (.pair a b)

def specializeTwoP : Program :=
  let s := Program.fst .arg
  let x := Program.fst (.snd .arg)
  let y := Program.snd (.snd .arg)
  call2 NativeProofTermSpecialize.specializeTermState
    (call2 NativeProofTermSpecialize.specializeTermState s x) y

theorem specializeTwoP_exact (d : V) (b : F V 2)
    (x y : Bootstrapping.Term V ℒₒᵣ) (hd : Proof 0 d (∀' ∀' b : F V 0).val) :
    let out := specializeTwoP.eval ⟪⟪d,(∀' ∀' b : F V 0).val⟫,x.val,y.val⟫
    π₂ out = (b.subst ![y,x]).val ∧ Proof 0 (π₁ out) (π₂ out) := by
  let B : F V 1 := b.subst ![#'0,x.bShift]
  let st := NativeProofTermSpecialize.specializeTermState.eval
    ⟪⟪d,(∀' ∀' b : F V 0).val⟫,x.val⟫
  have h1 : IsSemiformula ℒₒᵣ 1 (∀' b : F V 1).val := by exact_mod_cast
    (∀' b : F V 1).isSemiformula
  have hx : IsTerm ℒₒᵣ x.val := by exact_mod_cast x.isSemiterm
  have H := NativeProofTermSpecialize.specializeTermState_checked h1 hx hd
  have e : π₂ st = (∀' B : F V 0).val := by
    have ee := H.1
    change π₂ st = ((∀' b : F V 1).subst ![x]).val at ee
    simpa [B,Bootstrapping.SemitermVec.q] using ee
  have hb : IsSemiformula ℒₒᵣ 1 B.val := by exact_mod_cast B.isSemiformula
  have hy : IsTerm ℒₒᵣ y.val := by exact_mod_cast y.isSemiterm
  have hp : Proof 0 (π₁ st) (∀' B : F V 0).val := e ▸ H.2
  have H₂ := NativeProofTermSpecialize.specializeTermState_checked hb hy hp
  have e₂ : B.subst ![y] = b.subst ![y,x] := by
    simp only [B,Bootstrapping.Semiformula.substs_substs]
    congr 1
    funext j
    fin_cases j <;> simp [Bootstrapping.Semiterm.bShift_substs_sing]
  have eq : st = ⟪π₁ st,(∀' B : F V 0).val⟫ :=
     ((pair_unpair st).symm).trans (congrArg (fun t => ⟪π₁ st,t⟫) e)
  dsimp only
  simp only [specializeTwoP,call2,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair]
  change let out := NativeProofTermSpecialize.specializeTermState.eval ⟪st,y.val⟫
         π₂ out = _ ∧ Proof 0 (π₁ out) (π₂ out)
  rw [eq]
  exact ⟨H₂.1.trans (congrArg (fun t : F V 0 => t.val) e₂),H₂.2⟩

end
end PropSnd.NumeralRule.NativeDeductionMonoSpecialize
