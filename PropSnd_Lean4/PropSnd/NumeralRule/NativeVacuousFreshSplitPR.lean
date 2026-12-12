import PropSnd.NumeralRule.NativeVacuousTerminalPR
import PropSnd.NumeralRule.NativeOrAbsorbFreshPR
import PropSnd.NumeralRule.NativeInheritedFreshPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof PositiveHistory NativeFixedNormalize
  NativeOpenRankMono WitnessVectorBase NativeInheritedArithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1300000
private abbrev FConv (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TConv (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private def tailC : ℕ → Program
  | 0 => .arg
  | n+1 => .snd (tailC n)
private def headC (n : ℕ) : Program := .fst (tailC n)
private def exC (M : Program) : Program := .plus (.pair (.constant 7) M) .one

/-- Actual dynamic numeric sentence argument p may denote any closed
old code. The terminal uses p itself as the constant witness. -/
def vacuousFreshSplitP : Program :=
  let k := headC 0
  let p := headC 1
  let M := headC 2
  let A := headC 3
  let s := headC 4
  let R := headC 5
  let P := headC 6
  let H := headC 7
  let T := headC 8
  let Q := tailC 9
  let dT := .fst (.call vacuousTerminalStateP (.pair p k))
  let dQ := .call inheritedQueryP (.pair p (.pair A (.pair s R)))
  let d := .call inheritedJoinP (.pair s (.pair H (.pair M (.pair p (.pair T (.pair Q (.pair dT dQ)))))))
  .call orAbsorbFreshP (.pair s (.pair P (.pair (exC M) d)))

theorem vacuousFreshSplitP_primrec : Primrec (Native.run vacuousFreshSplitP) := Native.run_primrec _

attribute [local irreducible] vacuousTerminalStateP inheritedQueryP inheritedJoinP orAbsorbFreshP in
theorem vacuousFreshSplitP_checked (i K : V) (p : TConv V) :
    let k := SNum K
    let A := rankMatrix vectorNamedProvability i K
    let M := d3FreshBody i K p
    let s := openSentGuard p
    let R := inheritedRangeAt p
    let P := d3RankPred i K p
    let H := s ⋏ P
    let T := openTerminalAt k p p
    let Q : FConv V 0 := ∀' (R ➝ A)
    Proof 0 (vacuousFreshSplitP.eval ⟪k.val,p.val,M.val,A.val,s.val,R.val,P.val,H.val,T.val,Q.val⟫)
      ((s ➝ d3RankPred (i+1) K p ➝ d3FreshBranch i K p) : FConv V 0).val := by
  intro k A M s R P H T Q
  let f := d3FreshBranch i K p
  let t := vacuousTerminalStateP.eval ⟪p.val,k.val⟫
  let u := inheritedQueryP.eval ⟪p.val,A.val,s.val,R.val⟫
  have ht := vacuousTerminalStateP_checked k p
  change π₂ t = (s ➝ T).val ∧ Proof 0 (π₁ t) (π₂ t) at ht
  have hT : Proof 0 (π₁ t) (s ➝ T).val := ht.1 ▸ ht.2
  have hQ : Proof 0 u (H ➝ Q).val := inheritedQueryP_checked p A
  have e : substs1 ℒₒᵣ p.val M.val = T.val ^⋏ Q.val := by
    change (M.subst ![p]).val = (T ⋏ Q).val
    exact congrArg (fun f : FConv V 0 => f.val) (inheritedBody_instance i K p p)
  let d := inheritedJoinP.eval ⟪s.val,H.val,M.val,p.val,T.val,Q.val,π₁ t,u⟫
  have hd : Proof 0 d (neg ℒₒᵣ s.val ^⋎ neg ℒₒᵣ H.val ^⋎ f.val) :=
    inheritedJoinP_checked s.isSemiformula_zero H.isSemiformula_zero M.isSemiformula_one
      p.isSemiterm T.isSemiformula_zero Q.isSemiformula_zero e hT hQ
  have hF := orAbsorbFreshP_checked s.isSemiformula_zero P.isSemiformula_zero f.isSemiformula_zero hd
  rw [d3RankPred_succ]
  simpa [vacuousFreshSplitP,tailC,headC,exC,qqEx,d,t,u,f,d3FreshBranch] using hF

end
end PropSnd.NumeralRule.NativeJointTerminal

