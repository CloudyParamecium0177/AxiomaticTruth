import PropSnd.NumeralRule.NativeModusPonensPR

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Read the actual native implication target from a proof state.
Input ⟪⟪major, ¬p∨q⟫,minor⟫; output ⟪proof of q,q⟫. -/
def mpState : Program :=
  let s := Program.fst .arg
  let data := Program.snd (.minus (.snd s) .one)
  let p := .call nativeNegProgram (.fst data)
  let q := Program.snd data
  .pair (.call mpProofProgram (.pair p (.pair q (.pair (.fst s) (.snd .arg))))) q

theorem mpState_exact {p q d t : V} (hp : IsFormula ℒₒᵣ p) :
    mpState.eval ⟪⟪d,neg ℒₒᵣ p ^⋎ q⟫,t⟫ =
      ⟪mpProofProgram.eval ⟪p,q,d,t⟫,q⟫ := by
  have hn : nativeNegProgram.eval (neg ℒₒᵣ p) = p :=
    (nativeNegCode_exact hp.isUFormula.neg).trans hp.isUFormula.neg_neg
  simp [mpState,qqOr,hn]

theorem mpState_checked {K p q s t : V} (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (hs : π₂ s = (neg ℒₒᵣ p ^⋎ q)) (hd : Proof K (π₁ s) (π₂ s))
    (ht : Proof K t p) :
    π₂ (mpState.eval ⟪s,t⟫) = q ∧ Proof K (π₁ (mpState.eval ⟪s,t⟫)) q := by
  have h : s = ⟪π₁ s,neg ℒₒᵣ p ^⋎ q⟫ :=
    ((pair_unpair s).symm).trans (congrArg (fun y => ⟪π₁ s,y⟫) hs)
  rw [hs] at hd
  rw [h,mpState_exact hp,pi₁_pair,pi₂_pair]
  exact ⟨rfl, mpProofProgram_checked hp hq hd ht⟩

theorem mpState_primrec : Primrec (Native.run mpState) := Native.run_primrec _

#print axioms mpState_checked
#print axioms mpState_primrec
end
end PropSnd.NumeralRule.FinitePAProof