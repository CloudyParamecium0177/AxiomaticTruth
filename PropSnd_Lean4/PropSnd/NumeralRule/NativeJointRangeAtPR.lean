import PropSnd.NumeralRule.NativeJointPayloadPR
import PropSnd.NumeralRule.NativeJointRangeQueryPR
import PropSnd.NumeralRule.NativeOpenRankAndCode

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeFixedNormalize NativeOpenRankMono
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev T (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
open PositiveHistory WitnessVectorBase NativeInheritedArithmetic JointChart

attribute [local irreducible] andRangeLookupStateP openRankAndCodeP queryBodyP rankMatrixP jointRangeQueryP
/-- Recover the two literal lookup matrices from the result formula of
the already checked arithmetic lookup specialization. -/
def lookupChartP : Program :=
  let m := Program.call shiftTermP (atP 0)
  let n := Program.call shiftTermP (atP 1)
  let s := Program.call shiftTermP (tl 2)
  let z := Program.snd (.call andRangeLookupStateP (.pair (vP 0) (.pair s (.pair n m))))
  let drop := fun a => Program.call rP a
  let L₁ := Program.call sndP (drop (drop (drop (drop z))))
  let L := Program.call sndP L₁
  let Q := Program.call sndP (.call freeP L₁)
  .pair L (.pair Q (.call freeP Q))

open private openAndRangeOuter_exact from PropSnd.NumeralRule.PositiveHistoryD2LookupLogic in
theorem lookupChartP_exact (m n s : T V) :
    let L := openAndRangeBody m.shift n.shift (&'0)
    let Q := openAndRangeOuter L
    lookupChartP.eval ⟪m.val,n.val,s.val⟫ = ⟪L.val,Q.val,Q.free.val⟫ := by
  intro L Q
  have e : (vP 0).eval ⟪m.val,n.val,s.val⟫ = (&'0 : T V).val := by
    simpa using vP_exact 0 (⟪m.val,n.val,s.val⟫ : V)
  have h := (andRangeLookupStateP_checked m.shift n.shift s.shift (&'0)).1
  simp only [lookupChartP,atP,tl,Program.eval_pair,Program.eval_call,Program.eval_snd,
    Program.eval_fst,Program.eval_arg,pi₁_pair,pi₂_pair,e,shTerm,h,lookupTarget,
    rP_imp,openAndRangeLookup,sndP_ex,openP_exact,openAndRangeOuter_exact]
  rfl

/-- No input slot for a proof of the query. The only proof parameter is d,
a proof of the exact predecessor rank. -/
def rangeAtP : Program :=
  let i := atP 0
  let K := atP 1
  let S := atP 2
  let m := atP 3
  let n := atP 4
  let s := atP 5
  let W := atP 6
  let d := tl 7
  let R := Program.call antP (.call queryBodyP (.pair i (.pair K s)))
  let A := Program.call (rankMatrixP vectorNamedProvability) (.pair i K)
  let chart := Program.call lookupChartP (.pair m (.pair n s))
  let sh := fun t => Program.call shiftTermP t
  let q3 := fun t => Program.call queryBodyP (.pair i (.pair K (sh (sh (sh t)))))
  let st := Program.pair d (.call openRankAndCodeP (.pair i K))
  .call jointRangeQueryP (.pair S (.pair m (.pair n (.pair s (.pair W (.pair R (.pair A
    (.pair (.fst chart) (.pair (.fst (.snd chart)) (.pair (.snd (.snd chart))
    (.pair (q3 m) (.pair (q3 n) st))))))))))))

theorem rangeAtP_checked (i K : V) (m n s : T V) (X : F V 0) (S d : V)
    (hS : IsFormulaSet ℒₒᵣ S)
    (hW : neg ℒₒᵣ (openVectorAndGraph s m n ⋏ openMatrixTest m ⋏ openMatrixTest n ⋏ X : F V 0).val ∈ S)
    (hM : neg ℒₒᵣ (∀' d3RangeQueryBody i K m : F V 0).val ∈ S)
    (hN : neg ℒₒᵣ (∀' d3RangeQueryBody i K n : F V 0).val ∈ S)
    (hd : Proof 0 d (openRankAnd i K).val) :
    let W := openVectorAndGraph s m n ⋏ openMatrixTest m ⋏ openMatrixTest n ⋏ X
    PA.DerivationOf (rangeAtP.eval ⟪i,K,S,m.val,n.val,s.val,W.val,d⟫)
      (insert (∀' d3RangeQueryBody i K s : F V 0).val S) := by
  intro W
  simp only [rangeAtP,atP,tl,Program.eval_pair,Program.eval_call,Program.eval_snd,
    Program.eval_fst,Program.eval_arg,pi₁_pair,pi₂_pair,queryBodyP_exact,antecedent_exact,
    rankMatrixP_eval,lookupChartP_exact,shTerm,openRankAndCodeP_exact]
  exact jointRangeQueryP_checked i K m n s X S d hS hW hM hN hd

end
end PropSnd.NumeralRule.NativeJointTerminal

