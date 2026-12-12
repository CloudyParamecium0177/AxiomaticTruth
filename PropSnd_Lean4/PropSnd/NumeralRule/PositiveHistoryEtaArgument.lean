import PropSnd.NumeralRule.PositiveHistoryEtaSeed
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def historyBottomP : Program := .neg (.eqn .zero .zero)
theorem historyBottomP_eval (v : V) : historyBottomP.eval v = Code.neg (Code.eqn 0 0) := by
  simp only [historyBottomP,Program.neg,Program.eqn,Program.tag,Program.eval_constant,
    Program.eval_plus,Program.eval_times,Program.eval_pair,Program.eval_zero,Nat.cast_zero,
    Nat.cast_one,Nat.cast_ofNat,add_zero,Code.neg,Code.eqn]

noncomputable def historyBranchArgP : Program :=
  let p := Program.fst .arg
  let z := Program.fst (.snd .arg)
  let s := Program.snd (.snd .arg)
  let param := Program.pair p z
  .pair s (.pair p (.pair historyBottomP (.pair (.call historySeedP param) (.call historySeedBoundP param))))

theorem historyBranchArgP_exact (p z s : V) :
    historyBranchArgP.eval ⟪p,⟪z,s⟫⟫ =
      ⟪s,⟪p,⟪Code.neg (Code.eqn 0 0),⟪historySeed p z,historySeedBound p z⟫⟫⟫⟫ := by
  simp only [historyBranchArgP,historySeed,historySeedBound,
    Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,
    pi₁_pair,pi₂_pair,historyBottomP_eval]

end PropSnd.NumeralRule.PositiveHistory
