import PropSnd.NumeralRule.NativeNegativeSeeds
import PropSnd.NumeralRule.NativeDeductiveTarget

namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeDeductionMonoShape
open NativeDeductive (F Form SG nu bindP bindP_exact)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open private mk orP from PropSnd.NumeralRule.NativeDeductiveTarget
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

private def payload (a : Program) := Program.snd (.minus a .one)

private def replaceTail : Program :=
  let g := payload (payload (.fst .arg))
  let nS := Program.fst (payload g)
  let nI := Program.fst (payload (.snd (payload g)))
  let p := Program.fst (.snd .arg)
  let q := Program.snd (.snd .arg)
  mk 6 (mk 6 (orP nS (orP nI (orP p q))))

private theorem replaceTail_exact (a b c p q : F V 2) :
    replaceTail.eval ⟪(∀' ∀' (a ➝ b ➝ c) : Form V).val,p.val,q.val⟫ =
    (∀' ∀' (a ➝ b ➝ ∼p ➝ q) : Form V).val := by
  have h : (∼p ➝ q) = p ⋎ q := by simp [Bootstrapping.Semiformula.imp_def]
  rw [h]
  simp only [replaceTail,payload,mk,orP,Program.eval_plus,Program.eval_one,
    Program.eval_constant,Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,
    Program.eval_minus,pi₁_pair,pi₂_pair,Bootstrapping.Semiformula.val_all,
    Bootstrapping.Semiformula.val_imp,Bootstrapping.Semiformula.val_or,
    Bootstrapping.imp,qqAll,qqOr,add_tsub_cancel_right]
  rfl

def target : Program :=
  let i := Program.fst .arg
  let K := Program.snd .arg
  let p := Program.call bindP (.pair .one .arg)
  let q := Program.call bindP (.pair .zero (.pair (.plus i .one) K))
  .call replaceTail (.pair guardP (.pair p q))

theorem target_primrec : Primrec (Native.run target) := Native.run_primrec _

attribute [local irreducible] guardP bindP replaceTail in
theorem target_exact (i K : V) : target.eval ⟪i,K⟫ = (statement i K).val := by
  have e₀ := bindP_exact (i+1) K 0
  have e₁ := bindP_exact i K 1
  simp only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one] at e₀ e₁
  simp only [target,Program.eval_call,Program.eval_fst,Program.eval_snd,Program.eval_arg,
    Program.eval_pair,Program.eval_one,Program.eval_zero,Program.eval_plus,
    pi₁_pair,pi₂_pair,guardP_exact,e₀,e₁]
  let S := (⌜SG⌝ : F V 1).subst ![(#'1 : Tm V 2)]
  exact replaceTail_exact S (nHole i K) S ((rankPayload i K).subst ![#'1])
    ((rankPayload (i+1) K).subst ![#'0])

end
end PropSnd.NumeralRule.NativeNegative
