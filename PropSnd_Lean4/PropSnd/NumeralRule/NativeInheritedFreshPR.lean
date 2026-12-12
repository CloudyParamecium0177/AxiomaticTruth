import PropSnd.NumeralRule.NativeInheritedQueryPR
import PropSnd.NumeralRule.NativeInheritedJoinPR
import PropSnd.NumeralRule.PositiveHistoryD3FreshNative
import PropSnd.NumeralRule.NativeOpenRankMonoPR

namespace PropSnd.NumeralRule.NativeInheritedArithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeFixedNormalize PositiveHistory NativeOpenRankMono WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1250000
private abbrev FF (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TT (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private def termGuard (K p q a : TT V) : FF V 0 :=
  openSentGuard p ⋏ openSentGuard q ⋏ openImpGraph a p q ⋏ openVectorCheck K a
private def queryGuard (p : TT V) (A : FF V 1) : FF V 0 :=
  openSentGuard p ⋏ A.subst ![p]

open private d3FreshBody_instance from PropSnd.NumeralRule.PositiveHistoryD3FreshNative in
open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem inheritedBody_instance (i K : V) (p q : TT V) :
    (d3FreshBody i K q).subst ![p] =
      openTerminalAt (SNum K) q p ⋏
        (∀' (inheritedRangeAt p ➝ rankMatrix vectorNamedProvability i K)) := by
  rw [d3FreshBody_instance]
  rfl

private def fds : Nat → Program
  | 0 => .arg
  | i+1 => .snd (fds i)
private def fds1 (i : Nat) : Program := .fst (fds i)

/-- The independent coordinates are literal syntax, not proof witnesses.
Both checked antecedent proofs are computed from these coordinates. -/
def inheritedFreshP : Program :=
  let K := fds1 0
  let p := fds1 1
  let q := fds1 2
  let a := fds1 3
  let M := fds1 4
  let A := fds1 5
  let s := fds1 6
  let R := fds1 7
  let g := fds1 8
  let h := fds1 9
  let X := fds1 10
  let Y := fds 11
  let l := .fst (.call inheritedTerminalStateP (.pair a (.pair q (.pair p K))))
  let r := .call inheritedQueryP (.pair p (.pair A (.pair s R)))
  .call inheritedJoinP (.pair g (.pair h (.pair M (.pair p (.pair X (.pair Y (.pair l r)))))))

theorem inheritedFreshP_primrec : Primrec (Native.run inheritedFreshP) := Native.run_primrec _

attribute [local irreducible] inheritedTerminalStateP inheritedQueryP inheritedJoinP in
theorem inheritedFreshP_checked (i K : V) (p q a : TT V) :
    let k := SNum K
    let A := rankMatrix vectorNamedProvability i K
    let M := d3FreshBody i K q
    let s := openSentGuard p
    let R := inheritedRangeAt p
    let g := termGuard k p q a
    let h := queryGuard p A
    let X := openTerminalAt k q p
    let Y : FF V 0 := ∀' (R ➝ A)
    Proof 0 (inheritedFreshP.eval ⟪k.val,p.val,q.val,a.val,M.val,A.val,s.val,R.val,g.val,h.val,X.val,Y.val⟫)
      ((g ➝ h ➝ d3FreshBranch i K q) : FF V 0).val := by
  intro k A M s R g h X Y
  let z := inheritedTerminalStateP.eval ⟪a.val,q.val,p.val,k.val⟫
  let y := inheritedQueryP.eval ⟪p.val,A.val,s.val,R.val⟫
  have hz := inheritedTerminalStateP_checked k p q a
  change π₂ z = (g ➝ X).val ∧ Proof 0 (π₁ z) (π₂ z) at hz
  have hT : Proof 0 (π₁ z) (g ➝ X).val := hz.1 ▸ hz.2
  have hQ : Proof 0 y (h ➝ Y).val := inheritedQueryP_checked p A
  have hB : substs1 ℒₒᵣ p.val M.val = X.val ^⋏ Y.val := by
    change (M.subst ![p]).val = (X ⋏ Y).val
    exact congrArg (fun f : FF V 0 => f.val) (inheritedBody_instance i K p q)
  have hJ := inheritedJoinP_checked g.isSemiformula_zero h.isSemiformula_zero M.isSemiformula_one
    p.isSemiterm X.isSemiformula_zero Y.isSemiformula_zero hB hT hQ
  simpa [inheritedFreshP,fds,fds1,z,y] using hJ

end
end PropSnd.NumeralRule.NativeInheritedArithmetic
