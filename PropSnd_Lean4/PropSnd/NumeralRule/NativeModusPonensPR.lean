import PropSnd.NumeralRule.FinitePremiseReverse
import PropSnd.NumeralRule.NativeNegPR

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def ptag (tag : Nat) (s args : Program) : Program :=
  .plus (.pair s (.pair (.constant tag) args)) .one
private def pneg (p : Program) : Program := .call nativeNegProgram p
private def por (p q : Program) : Program := .plus (.pair (.constant 5) (.pair p q)) .one

/-- Actual native PA proof-code MP, without requiring caller to supply
the syntactic negations or the intermediate nodes. Input ⟪p,q,major,minor⟫. -/
def mpProofProgram : Program :=
  let p := Program.fst .arg
  let q := Program.fst (.snd .arg)
  let major := Program.fst (.snd (.snd .arg))
  let minor := Program.snd (.snd (.snd .arg))
  let c := por (pneg p) q
  let s := Program.ins q .zero
  let r := Program.ins (pneg c) s
  let a := ptag 6 (.ins c s) major
  let l := ptag 6 (.ins p r) minor
  let h := ptag 0 (.ins (pneg q) r) q
  let b := ptag 2 r (.pair p (.pair (pneg q) (.pair l h)))
  ptag 8 s (.pair c (.pair a b))

theorem mpProofProgram_primrec : Primrec (Native.run mpProofProgram) :=
  Native.run_primrec _

theorem mpProofProgram_exact {p q : V} (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q)
    (major minor : V) :
    mpProofProgram.eval ⟪p,q,major,minor⟫ = mpProofCode p q major minor := by
  have ep : nativeNegProgram.eval p = neg ℒₒᵣ p := nativeNegCode_exact hp.isUFormula
  have eq' : nativeNegProgram.eval q = neg ℒₒᵣ q := nativeNegCode_exact hq.isUFormula
  have ec : nativeNegProgram.eval (neg ℒₒᵣ p ^⋎ q) = neg ℒₒᵣ (neg ℒₒᵣ p ^⋎ q) :=
    nativeNegCode_exact (by simp [hp.isUFormula,hq.isUFormula])
  simp only [qqOr] at ec
  simp [mpProofProgram,ptag,pneg,por,ep,eq',ec,mpProofCode,qqOr,cutRule,wkRule,andIntro,axL,
    singleton_eq_insert,emptyset_def]

theorem mpProofProgram_checked {K p q major minor : V} (hp : IsFormula ℒₒᵣ p)
    (hq : IsFormula ℒₒᵣ q) (hm : Proof K major (neg ℒₒᵣ p ^⋎ q)) (hn : Proof K minor p) :
    Proof K (mpProofProgram.eval ⟪p,q,major,minor⟫) q := by
  rw [mpProofProgram_exact hp hq]
  exact mpProofCode_ok hp hq hm hn

#print axioms mpProofProgram_checked
#print axioms mpProofProgram_primrec
end
end PropSnd.NumeralRule.FinitePAProof
