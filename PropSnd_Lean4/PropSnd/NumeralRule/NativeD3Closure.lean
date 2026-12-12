import PropSnd.NumeralRule.NativeD3CloseEx
import PropSnd.NumeralRule.NativeD3Target

/-! Use the term-level consequence producer at three *free names*, then
close the existential left guard and the two universal parameters. -/
namespace PropSnd.NumeralRule.NativeD3PR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeDeductive
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 300000

open Pat PositiveHistory NativeDeductionMonoShape
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof
open private slots1 slots2 slots3 from PropSnd.NumeralRule.NativeDeductivePackShape
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

private def guardMatrix (K : V) : F V 1 :=
  (⌜IG⌝ : F V 3).subst ![#'0,(name 1).bShift,(name 0).bShift] ⋏
    (⌜SG⌝ : F V 1).subst ![(name 0).bShift] ⋏
    (⌜VG⌝ : F V 2).subst ![nu K,#'0]

private theorem guard_open (i K : V) :
    out (sign i K) (h 1 0) = ∃' guardMatrix K := by
  simp [out,h,Pat.read,sign,hcHole,Bootstrapping.Semiformula.substs_substs]
  simp only [HC,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,
    Bootstrapping.Semiformula.substs_ex,Bootstrapping.Semiformula.substs_and,slots1,slots2,slots3]
  simp [guardMatrix,Bootstrapping.SemitermVec.q]

private theorem guard_free (K : V) :
    (guardMatrix K).free =
      openImpGraph (name 0) (name 2) (name 1) ⋏ openSentGuard (name 1) ⋏
        openVectorCheck (nu K) (name 0) := by
  simp [guardMatrix,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs,quote_shift_fixed,openImpGraph,
    openSentGuard,openVectorCheck,one_add_one_eq_two,name]

def freeConsequence (i K : V) : Form V :=
  (openImpGraph (name 0) (name 2) (name 1) ⋏ openSentGuard (name 1) ⋏
    openVectorCheck (nu K) (name 0)) ➝
    d3RankPred i K (name 2) ➝ d3RankPred i K (name 1)

attribute [local irreducible] closeTwo

private theorem closeSchema (A : Sig V) (R : Pat) (G : F V 1) (d : V)
    (hg : out A (h 1 0) = ∃' G)
    (hd : Proof 0 d (G.free ➝ (out A R).shift).val) :
    let u := out A (.full (.full (arr (h 1 0) R)))
    Proof 0 (closeTwo.eval ⟪u.val,d⟫) u.val := by
  let E := arr (h 1 0) R
  let m : F V 1 := Pat.read A (up name) (.full E)
  let b : F V 1 := Pat.read A (up name) E
  have all_eq (P : Pat) : out A (.full P) = ∀' Pat.read A (up name) P := by
    rw [out,Pat.read]
  have hm : m.free = ∀' b := (out_eigen A (.full E)).trans (all_eq E)
  have hb : b.free = (∃' G) ➝ out A R := by
    rw [show b.free = out A E from out_eigen A E]
    simp only [E,out,read_arr]
    exact congrArg (fun t : Form V => t ➝ out A R) hg
  dsimp only
  rw [all_eq]
  exact closeTwo_ok m b G (out A R) hm hb hd

private theorem shift_rank_tail (i K : V) :
    (out (sign i K) (arr (pred 2 1) (pred 2 0))).shift =
      d3RankPred i K (name 2) ➝ d3RankPred i K (name 1) := by
  rw [←out_shift]
  change out (sign i K) (arr (pred 2 2) (pred 2 1)) = _
  rw [out,read_arr]
  rfl

theorem close_consequence (i K : V) {d : V} (hd : Proof 0 d (freeConsequence i K).val) :
    Proof 0 (closeTwo.eval ⟪(closure i K).val,d⟫) (closure i K).val := by
  rw [←closure_exact,consP]
  apply closeSchema (sign i K) (arr (pred 2 1) (pred 2 0)) (guardMatrix K) d (guard_open i K)
  rw [guard_free,shift_rank_tail]
  exact hd

private def freeCode (k : Nat) : Program := .plus (.pair .one (.constant k)) .one
private theorem freeCode_exact (k : Nat) (x : V) :
    (freeCode k).eval x = (name (V:=V) k).val := by
  simp [freeCode,name,Bootstrapping.Semiterm.fvar,qqFvar]

def concludeP (lift : Program) : Program :=
  let z := Program.pair (.fst .arg) (.pair (.snd .arg)
    (.pair (freeCode 2) (.pair (freeCode 1) (freeCode 0))))
  .call closeTwo (.pair closureTargetP (.call lift z))

attribute [local irreducible] closureTargetP in
theorem concludeP_checked (lift : Program) (i K : V)
    (h : Proof 0 (lift.eval ⟪i,K,(name 2).val,(name 1).val,(name 0).val⟫)
      (freeConsequence i K).val) :
    Proof 0 ((concludeP lift).eval ⟪i,K⟫) (closure i K).val := by
  simp only [concludeP,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
    Program.eval_arg,pi₁_pair,pi₂_pair,freeCode_exact,closureTargetP_exact]
  exact close_consequence i K h

end
end PropSnd.NumeralRule.NativeD3PR
