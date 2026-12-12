import PropSnd.NumeralRule.NativeD3Closure
import PropSnd.NumeralRule.NativeD3Coefficient
import PropSnd.NumeralRule.NativeD3LiteralEnd

/-! Open positive introspection by internal recursion on the rank. Its
inductive assertion is the arithmetic checker on the computed proof and
the computed open target. -/
namespace PropSnd.NumeralRule.NativeD3PR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeDeductive
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic PositiveHistory

def LiftOK (lift : Program) (i K : V) : Prop :=
  Proof 0 (lift.eval ⟪i,K,(name 2).val,(name 1).val,(name 0).val⟫)
    (freeConsequence i K).val

def stepP (lift : Program) : Program :=
  let x := Program.fst .arg
  let next := Program.pair (.plus (.fst x) .one) (.snd x)
  let C := Program.pair (.call (concludeP lift) x) (.call closureTargetP x)
  let I := Program.pair (.snd .arg) (.call openTargetP x)
  let S := Program.call transferState x
  .call (threeCut d3Tree) (.pair C (.pair I (.pair S (.call openTargetP next))))

attribute [local irreducible] d3Tree threeCut concludeP closureTargetP openTargetP transferState in
theorem stepP_checked (lift : Program) (i K d : V) (hl : LiftOK lift i K)
    (hi : Proof 0 d (d3Open i K).val) :
    Proof 0 ((stepP lift).eval ⟪⟪i,K⟫,d⟫) (d3Open (i+1) K).val := by
  have h := d3_valid (sign i K)
  rw [closure_exact,prior_exact,←transfer_exact,next_exact] at h
  have hv := transferState_checked i K
  have he := threeCut_checked h (concludeP_checked lift i K hl) hi hv.1
  rw [←hv.2,pair_unpair] at he
  simp only [stepP,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,Program.eval_plus,Program.eval_one,pi₁_pair,pi₂_pair,closureTargetP_exact,
    openTargetP_exact]
  exact he

def openProofP (lift : Program) : Program :=
  .recN (.fst zeroSeedP) (.call (stepP lift) (.pair (.pair Program.k Program.par) Program.acc))

attribute [local irreducible] zeroSeedP stepP openTargetP in
theorem openProofP_checked (lift : Program) (i K : V) (hl : ∀ j : V, LiftOK lift j K) :
    Proof 0 ((openProofP lift).eval ⟪i,K⟫) (d3Open i K).val := by
  let PA := (𝗣𝗔 : ArithmeticTheory)
  have h : ∀ j : V, PA.Proof ((openProofP lift).eval ⟪j,K⟫)
      (openTargetP.eval ⟪j,K⟫) := by
    apply paInd
    · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
      unfold PA
      arith_def
    · rw [openTargetP_exact]
      simpa only [openProofP,Program.eval_rec_zero,Program.eval_fst] using
        (proof_empty _ _).mp (zeroSeedP_checked K)
    · intro j ih
      rw [openTargetP_exact] at ih ⊢
      have hh := stepP_checked lift j K _ (hl j) ((proof_empty _ _).mpr ih)
      simpa only [openProofP,Program.eval_rec_succ,Program.eval_call,Program.eval_pair,Program.eval_fst,
        Program.eval_snd,Program.eval_arg,Program.k,Program.par,Program.acc,pi₁_pair,pi₂_pair] using
        (proof_empty _ _).mp hh
  exact (proof_empty _ _).mpr ((openTargetP_exact i K) ▸ h i)

def openStateP (lift : Program) : Program := .pair (openProofP lift) openTargetP
def opaqueP (lift : Program) := NativeD1Wire.d3FromStateP (openStateP lift)

theorem opaqueP_primrec (lift : Program) : Primrec (Native.run (opaqueP lift)) :=
  Native.run_primrec _

open WitnessVectorBase NativeLobOpaqueDiagonal NamedEncode
attribute [local irreducible] vectorNamedProvability opaqueDiag openProofP openTargetP in
theorem opaqueP_checked (lift : Program) (i K : V) (hl : ∀ j : V, LiftOK lift j K) :
    let L := opaqueDiag vectorNamedProvability i K
    let R := Internal.atCode vectorNamedProvability i K
    Proof 0 ((opaqueP lift).eval ⟪i,K⟫) (encodeFormula (Code.imp (R L) (R (R L)))) := by
  apply NativeD1Wire.d3FromStateP_checked
  · rw [openStateP,Program.eval_pair,pi₁_pair]
    exact openProofP_checked lift i K hl
  · rw [openStateP,Program.eval_pair,pi₂_pair,openTargetP_exact]

end
end PropSnd.NumeralRule.NativeD3PR
