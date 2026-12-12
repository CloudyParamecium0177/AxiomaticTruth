import PropSnd.NumeralRule.NativeTermReflexivityPR

namespace PropSnd.NumeralRule.NativeTermEqualityLeafPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
def rawConsP (a b : Program) : Program := .plus (.pair a b) .one
def rawEqP (a b : Program) : Program :=
  .plus (.pair .zero (.pair (.constant 2) (.pair (.constant eqIndex)
    (rawConsP a (rawConsP b .zero))))) .one

@[simp] theorem rawEqP_exact (a b : Program) (x : V) :
    (rawEqP a b).eval x = qqEQ (a.eval x) (b.eval x) := by
  simp [rawEqP,rawConsP,qqEQ,qqRel,adjoin_def]

def termEqualityContext (h t u : V) : V := insert (qqEQ t u) ({h}:V)

/-- Actual guarded base for a term leaf: reflexivity if the names are
literally identical, native initial complementarity otherwise. -/
def termEqualityLeafP : Program :=
  let h := Program.fst .arg
  let t := Program.fst (.snd .arg)
  let u := Program.snd (.snd .arg)
  let E := rawEqP t u
  let S := Program.ins E (.ins h .zero)
  let r := Program.call termReflexivityProgram t
  let wk := Program.plus (.pair S (.pair (.constant 6) r)) .one
  let ax := Program.plus (.pair S (.pair .zero E)) .one
  .condEq t u wk ax

theorem termEqualityLeafP_primrec : Primrec (Native.run termEqualityLeafP) := Native.run_primrec _

set_option maxHeartbeats 850000 in
theorem termEqualityLeafP_checked {h t u : V}
    (hh : IsFormula ℒₒᵣ h) (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u)
    (hguard : t = u ∨ h = neg ℒₒᵣ (qqEQ t u)) :
    PA.DerivationOf (termEqualityLeafP.eval ⟪h,t,u⟫) (termEqualityContext h t u) := by
  let S := termEqualityContext h t u
  let T : Bootstrapping.Term V ℒₒᵣ := ⟨t,ht⟩
  let U : Bootstrapping.Term V ℒₒᵣ := ⟨u,hu⟩
  have heq : IsFormula ℒₒᵣ (qqEQ t u) := (T ≐ U).isSemiformula_zero
  have hwf : IsFormulaSet ℒₒᵣ S := by simp [S,termEqualityContext,heq,hh]
  have hIn : qqEQ t u ∈ S := by simp [S,termEqualityContext]
  by_cases e : t = u
  · subst u
    have hp : PA.DerivationOf (termReflexivityProgram.eval t) ({qqEQ t t}:V) :=
      (proof_empty _ _).mp (termReflexivityProgram_checked ht)
    have hsub : ({qqEQ t t}:V) ⊆ S := by
      intro x hx
      have ex : x = qqEQ t t := by simpa using hx
      rwa [ex]
    have H : PA.DerivationOf (Bootstrapping.wkRule S (termReflexivityProgram.eval t)) S :=
      ⟨by simp,Theory.Derivation.wkRule hwf hsub hp⟩
    simpa [termEqualityLeafP,S,termEqualityContext,wkRule,singleton_eq_insert,emptyset_def] using H
  · have hN : neg ℒₒᵣ (qqEQ t u) ∈ S := by simp [S,termEqualityContext,hguard.resolve_left e]
    have H : PA.DerivationOf (Bootstrapping.axL S (qqEQ t u)) S :=
      ⟨by simp,Theory.Derivation.axL hwf hIn hN⟩
    simpa [termEqualityLeafP,S,termEqualityContext,axL,e,singleton_eq_insert,emptyset_def] using H

end
end PropSnd.NumeralRule.NativeTermEqualityLeafPR
