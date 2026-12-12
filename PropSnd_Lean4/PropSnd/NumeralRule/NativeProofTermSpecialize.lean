import PropSnd.NumeralRule.NativeProofNumeralSpecialize

/-! Same-checker specialization at arbitrary internal term codes,
including native free names. -/
namespace PropSnd.NumeralRule.NativeProofTermSpecialize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeOpen FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Input ((proof, universal formula), term). Output actual checked
proof code and target code of the native term instance. -/
def specializeTermState : Program :=
  let d := Program.fst (.fst .arg)
  let m := Program.snd (.minus (.snd (.fst .arg)) .one)
  let t := Program.snd .arg
  let b := Program.call substs1P (.pair t m)
  .pair (.call universalElimProgram (.pair d (.pair m (.pair t b)))) b

theorem specializeTermState_primrec : Primrec (Native.run specializeTermState) :=
  Native.run_primrec _

theorem specializeTermState_exact (d m t : V) (hm : IsSemiformula ℒₒᵣ 1 m)
    (ht : IsTerm ℒₒᵣ t) :
    let b := substs1 ℒₒᵣ t m
    specializeTermState.eval ⟪⟪d,(^∀ m : V)⟫,t⟫ =
      ⟪universalElimCode m t b d,b⟫ := by
  have h := substs1P_exact ht hm
  have e : π₂ ((^∀ m : V)-1) = m := by simp [qqAll]
  simp only [specializeTermState,Program.eval_pair,Program.eval_call,Program.eval_fst,
    Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair,Program.eval_minus,
    Program.eval_one,e,h,universalElimCode]

theorem specializeTermState_checked {K d m t : V}
    (hm : IsSemiformula ℒₒᵣ 1 m) (ht : IsTerm ℒₒᵣ t) (hd : Proof K d (^∀ m)) :
    let state := specializeTermState.eval ⟪⟪d,(^∀ m : V)⟫,t⟫
    π₂ state = substs1 ℒₒᵣ t m ∧ Proof K (π₁ state) (π₂ state) := by
  dsimp only
  rw [specializeTermState_exact d m t hm ht]
  simpa only [pi₁_pair,pi₂_pair,true_and] using universalElimCode_ok hm ht rfl hd

end
end PropSnd.NumeralRule.NativeProofTermSpecialize
