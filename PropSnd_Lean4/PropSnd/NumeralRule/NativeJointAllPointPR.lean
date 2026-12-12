import PropSnd.NumeralRule.NativeUniversalElimPR
import PropSnd.NumeralRule.NativeOpenFormulaProgram

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeOpen
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private def nodeA (s : Program) (tag : Nat) (u : Program) : Program :=
  .plus (.pair s (.pair (.constant tag) u)) .one

/-- Specialize the two actual universal queries in the deepest joint
range context. The target instance is recorded in that same context. -/
def nativeJointAllPointP : Program :=
  let S := Program.fst .arg
  let M := Program.fst (.snd .arg)
  let t := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let A := Program.plus (.pair (.constant 6) M) .one
  let nM := .call nativeNegProgram M
  let nA := .plus (.pair (.constant 7) nM) .one
  let R := .ins nA S
  let p := .call substs1P (.pair t M)
  let n := .call nativeNegProgram p
  let init := nodeA (.ins n R) 0 p
  let r := nodeA R 5 (.pair nM (.pair t init))
  nodeA S 8 (.pair A (.pair d r))

theorem nativeJointAllPointP_primrec : Primrec (Native.run nativeJointAllPointP) := Native.run_primrec _

attribute [local irreducible] substs1P nativeNegProgram in
theorem nativeJointAllPointP_checked {S M t d : V}
    (hS : IsFormulaSet ℒₒᵣ S) (hM : IsSemiformula ℒₒᵣ 1 M)
    (ht : IsTerm ℒₒᵣ t) (hMem : substs1 ℒₒᵣ t M ∈ S)
    (hD : PA.DerivationOf d (insert (^∀ M) S)) :
    PA.DerivationOf (nativeJointAllPointP.eval ⟪S,M,t,d⟫) S := by
  let A := ^∀ M
  let nM := neg ℒₒᵣ M
  let nA := ^∃ nM
  let R := insert nA S
  let p := substs1 ℒₒᵣ t M
  let n := neg ℒₒᵣ p
  have vnM : IsSemiformula ℒₒᵣ 1 nM := hM.neg
  have vnA : IsFormula ℒₒᵣ nA := by simp [nA,vnM]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,vnA,hS]
  have hp : IsFormula ℒₒᵣ p := hM.substs1 ht
  have hsub : substs1 ℒₒᵣ t nM = n := by
    let φ : Bootstrapping.Semiformula V ℒₒᵣ 1  := ⟨M,by simpa using hM⟩
    let τ : Bootstrapping.Term V ℒₒᵣ := ⟨t,ht⟩
    change (((∼φ).subst ![τ]).val) = (∼(φ.subst ![τ])).val
    rw [Bootstrapping.Semiformula.substs_neg (L:=ℒₒᵣ)]
  let w := axL (insert n R) p
  have hw : PA.DerivationOf w (insert n R) :=
    ⟨by simp [w],Theory.Derivation.axL (by simp [n,hp,hR]) (by simp [R,hMem,p]) (by simp [n])⟩
  have hw' : PA.DerivationOf w (insert (substs1 ℒₒᵣ t nM) R) := by rw [hsub]; exact hw
  let r := exIntro R nM t w
  have hr : PA.DerivationOf r R := ⟨by simp [r],Theory.Derivation.exIntro (by simp [R,nA]) ht hw'⟩
  have en : neg ℒₒᵣ A = nA := neg_all hM.isUFormula
  have hr' : PA.DerivationOf r (insert (neg ℒₒᵣ A) S) := by rw [en]; exact hr
  have enM : nativeNegProgram.eval M = nM := nativeNegCode_exact hM.isUFormula
  have enp : nativeNegProgram.eval p = n := nativeNegCode_exact hp.isUFormula
  have ep : substs1P.eval ⟪t,M⟫ = p := substs1P_exact ht hM
  have e : nativeJointAllPointP.eval ⟪S,M,t,d⟫ = cutRule S A d r := by
    simp [nativeJointAllPointP,nodeA,enM,enp,ep,A,nA,R,w,r,qqAll,qqEx,axL,exIntro,cutRule]
  rw [e]
  exact ⟨by simp,Theory.Derivation.cutRule hD hr'⟩

end
end PropSnd.NumeralRule.NativeJointTerminal
