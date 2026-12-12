import PropSnd.NumeralRule.NativeD3AtGuard
import PropSnd.NumeralRule.NativeDeductionMonoSpecialize
import PropSnd.NumeralRule.NativeLobFourCodes

/-! Last two universal eliminations and graph MP, compiled at any
internal rank. The input is the checker state for open D3, not its
metatheoretic provability. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (Circuit seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold

open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Witness WitnessVectorBase PositiveHistory NativeLobOpaqueDiagonal
open NamedEncode PropSnd.Arithmetic.Code NativeDeductionMonoSpecialize
open private numP numP_exact from PropSnd.NumeralRule.NativeOpaqueCircuitProof

def d3EndP (w : Wire) : Program :=
  let t := atW vectorNamedProvability w
  let x := Program.fst .arg
  let y := Program.call w.value x
  let z := Program.call t.value x
  let s := Program.call specializeTwoP (.pair (.snd .arg) (.pair (numP y) (numP z)))
  .fst (mp s (.call (d3AtGuardP w) x))

theorem d3EndP_primrec (w : Wire) : Primrec (Native.run (d3EndP w)) := Native.run_primrec _

attribute [local irreducible] specializeTwoP mpState vectorNamedProvability d3AtGuardP atW

theorem d3EndP_checked (w : Wire) (i K d : V) (hd : Proof 0 d (d3Open i K).val) :
    let p := w.value.eval ⟪i,K⟫
    let R := Internal.atCode vectorNamedProvability i K
    Proof 0 ((d3EndP w).eval ⟪⟪i,K⟫,d,(d3Open i K).val⟫)
      (encodeFormula (imp (R p) (R (R p)))) := by
  let p := w.value.eval ⟪i,K⟫
  let q := Internal.atCode vectorNamedProvability i K p
  let P := Internal.template vectorNamedProvability i K
  let X := d3RankPred i K (SNum p)
  let Y := d3RankPred i K (SNum q)
  have hs := specializeTwoP_exact d (d3OpenBody i K) (SNum p) (SNum q) hd
  have e := hs.1
  rw [d3OpenBody_apply] at e
  have ho := (checkedState (p:=at4 q i K p) (q:=X ➝ Y) hs.2 e
    (d3AtGuardP_checked w i K)).1
  dsimp only
  simp only [d3EndP,mp,Program.eval_fst,Program.eval_snd,Program.eval_call,Program.eval_pair,
    Program.eval_arg,pi₁_pair,pi₂_pair,numP_exact,atW_exact]
  have he : encodeFormula (imp q (Internal.atCode vectorNamedProvability i K q)) = (X ➝ Y).val := by
    change encodeFormula (imp (replace 0 (num p) P) (replace 0 (num q) P)) = _
    rw [encode_imp,(encode_signed _).2.2,←instantiate_encodeFormula,←instantiate_encodeFormula]
    rfl
  rw [he]
  exact ho

def d3FromStateP (s : Program) : Program :=
  .call (d3EndP (diagW vectorNamedProvability)) (.pair .arg s)

attribute [local irreducible] d3EndP diagW opaqueDiag

theorem d3FromStateP_checked (s : Program) (i K : V)
    (hd : Proof 0 (π₁ (s.eval ⟪i,K⟫)) (d3Open i K).val)
    (he : π₂ (s.eval ⟪i,K⟫) = (d3Open i K).val) :
    let L := opaqueDiag vectorNamedProvability i K
    let R := Internal.atCode vectorNamedProvability i K
    Proof 0 ((d3FromStateP s).eval ⟪i,K⟫) (encodeFormula (imp (R L) (R (R L)))) := by
  have h := d3EndP_checked (diagW vectorNamedProvability) i K _ hd
  dsimp only at h
  rw [diagW_exact] at h
  have e : s.eval ⟪i,K⟫ = ⟪π₁ (s.eval ⟪i,K⟫),(d3Open i K).val⟫ := by
    rw [←he,pair_unpair]
  rw [d3FromStateP,Program.eval_call,Program.eval_pair,Program.eval_arg,e]
  exact h

end
end PropSnd.NumeralRule.NativeD1Wire
