import PropSnd.NumeralRule.NativeLobDistributePR
import PropSnd.NumeralRule.NativeD1LobSides

/-! Exact code splices under an internally coded box. The separate
assumptions on D2 and D3 below concern the actual input proof codes,
not mere provability of the corresponding formulas. -/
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

open NamedEncode PropSnd.Arithmetic.Code PropSnd.Witness WitnessVectorBase
open NativeLobOpaqueDiagonal

def applyImpP (p q d e : Program) : Program :=
  .call mpProofProgram (.pair (.call encodeFormulaP p) (.pair (.call encodeFormulaP q) (.pair d e)))

theorem applyImpP_checked (p q d e : Program) (u a b : V)
    (hp : p.eval u = a) (hq : q.eval u = b)
    (hd : Proof 0 (d.eval u) (encodeFormula (imp a b)))
    (he : Proof 0 (e.eval u) (encodeFormula a)) :
    Proof 0 ((applyImpP p q d e).eval u) (encodeFormula b) := by
  rw [encode_imp,(encode_signed a).2.2] at hd
  simp only [applyImpP,Program.eval_call,Program.eval_pair,encodeFormulaP_exact,hp,hq]
  exact mpProofProgram_checked (encode_signed a).1 (encode_signed b).1 hd he

def boxAt (base : Semisentence ℒₒᵣ 2) (p : Program) := Program.call (Internal.atProgram base)
  (.pair (.fst .arg) (.pair (.snd .arg) p))

theorem boxAt_eval (base : Semisentence ℒₒᵣ 2) (p : Program) (i K : V) :
    (boxAt base p).eval ⟪i,K⟫ = Internal.atCode base i K (p.eval ⟪i,K⟫) := by
  simp only [boxAt,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,Internal.eval_atProgram]

def d2Sentence (base : Semisentence ℒₒᵣ 2) (i K p q : V) : V :=
  let R := Internal.atCode base i K
  imp (R (imp p q)) (imp (R p) (R q))

def boxMPP (base : Semisentence ℒₒᵣ 2) (p q d e : Program) : Program :=
  applyImpP (boxAt base (.imp p q)) (.imp (boxAt base p) (boxAt base q)) d e

attribute [local irreducible] applyImpP boxAt

theorem boxMPP_checked (base : Semisentence ℒₒᵣ 2) (p q d e : Program) (i K a b : V)
    (hp : p.eval ⟪i,K⟫ = a) (hq : q.eval ⟪i,K⟫ = b)
    (hd : Proof 0 (d.eval ⟪i,K⟫) (encodeFormula (d2Sentence base i K a b)))
    (he : Proof 0 (e.eval ⟪i,K⟫) (encodeFormula (Internal.atCode base i K (imp a b)))) :
    let R := Internal.atCode base i K
    Proof 0 ((boxMPP base p q d e).eval ⟪i,K⟫)
      (encodeFormula (imp (R a) (R b))) := by
  dsimp only [boxMPP]
  refine applyImpP_checked _ _ _ _ _ (Internal.atCode base i K (imp a b)) _ ?_ ?_ hd he
  · rw [boxAt_eval,interp_imp,hp,hq]
  · rw [interp_imp,boxAt_eval,boxAt_eval,hp,hq]

def distApplyP (x r a y d e f : Program) : Program :=
  .call distP (.pair x (.pair r (.pair a (.pair y (.pair d (.pair e f))))))

theorem distApplyP_checked (x r a y d e f : Program) (u X R A Y : V)
    (hx : x.eval u = X) (hr : r.eval u = R) (ha : a.eval u = A) (hy : y.eval u = Y)
    (hs : Sent X)
    (hd : Proof 0 (d.eval u) (encodeFormula (imp X R)))
    (he : Proof 0 (e.eval u) (encodeFormula (imp X A)))
    (hf : Proof 0 (f.eval u) (encodeFormula (imp R (imp A Y)))) :
    Proof 0 ((distApplyP x r a y d e f).eval u) (encodeFormula (imp X Y)) := by
  simp only [distApplyP,Program.eval_call,Program.eval_pair,hx,hr,ha,hy]
  exact distP_checked hs hd he hf

def botP : Program := .neg (.eqn .zero .zero)
def botCode : V := Code.neg (Code.eqn 0 0)

theorem botP_eval (u : V) : botP.eval u = (botCode : V) := by simp [botP,botCode]

def sideLP (base : Semisentence ℒₒᵣ 2) (bL dL dX d3 : Program) : Program :=
  let l := opaqueDiagP base
  let x := boxAt base l
  let z := Program.imp x botP
  let d := boxMPP base l z dL bL
  distApplyP x (boxAt base z) (boxAt base x) (boxAt base botP) d d3 dX

def sideRP (base : Semisentence ℒₒᵣ 2) (bR dR : Program) : Program :=
  boxMPP base (.imp (boxAt base botP) botP) (opaqueDiagP base) dR bR

attribute [local irreducible] opaqueDiag opaqueDiagP boxMPP distApplyP

theorem sideLP_checked (base : Semisentence ℒₒᵣ 2) (bL dL dX d3 : Program) (i K : V) :
    let R := Internal.atCode base i K
    let L := opaqueDiag base i K
    let X := R L
    let b := (botCode : V)
    let z := imp X b
    let ok := fun p v => Proof 0 (Program.eval p ⟪i,K⟫) (encodeFormula v)
    ok bL (R (imp L z)) →
    ok dL (d2Sentence base i K L z) →
    ok dX (d2Sentence base i K X b) →
    ok d3 (imp X (R X)) →
    ok (sideLP base bL dL dX d3) (imp X (R b)) := by
  dsimp only
  intro hb hd hf he
  let R := Internal.atCode base i K
  let L := opaqueDiag base i K
  let X := R L
  let z := imp X botCode
  let x := boxAt base (opaqueDiagP base)
  let zp := Program.imp x botP
  have hx : x.eval ⟪i,K⟫ = X := by unfold x X R L; rw [boxAt_eval,opaqueDiagP_exact]
  have hz : zp.eval ⟪i,K⟫ = z := by unfold zp z; rw [interp_imp,hx,botP_eval]
  have hm := boxMPP_checked base (opaqueDiagP base) zp dL bL i K L z
    (opaqueDiagP_exact base i K) hz hd hb
  change Proof 0 ((distApplyP x (boxAt base zp) (boxAt base x) (boxAt base botP) (boxMPP base (opaqueDiagP base) zp dL bL) d3 dX).eval ⟪i,K⟫) (encodeFormula (imp X (R botCode)))
  refine distApplyP_checked _ _ _ _ _ _ _ _ X (R z) (R X) (R botCode) hx ?_ ?_ ?_
    (Internal.sent_atCode base i K L) hm he hf
  · rw [boxAt_eval,hz]
  · rw [boxAt_eval,hx]
  · rw [boxAt_eval,botP_eval]

theorem sideRP_checked (base : Semisentence ℒₒᵣ 2) (bR dR : Program) (i K : V) :
    let R := Internal.atCode base i K
    let L := opaqueDiag base i K
    let b := (botCode : V)
    let s := imp (R b) b
    let ok := fun p v => Proof 0 (Program.eval p ⟪i,K⟫) (encodeFormula v)
    ok bR (R (imp s L)) →
    ok dR (d2Sentence base i K s L) →
    ok (sideRP base bR dR) (imp (R s) (R L)) := by
  dsimp only [sideRP]
  intro hb hd
  refine boxMPP_checked base _ _ _ _ i K _ _ ?_ (opaqueDiagP_exact base i K) hd hb
  rw [interp_imp,boxAt_eval,botP_eval]

end
end PropSnd.NumeralRule.NativeD1Wire
