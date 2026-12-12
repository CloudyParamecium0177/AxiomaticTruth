import PropSnd.NumeralRule.FinitePAProofEmpty
import PropSnd.Arithmetic.PrimitiveRecursive

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FInst (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev TInst (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
private def isd : Nat → Program
  | 0 => .arg
  | i+1 => .snd (isd i)
private def ifst (n : Nat) : Program := .fst (isd n)
private def nodeI (S : Program) (tag : ℕ) (a : Program) : Program :=
  .plus (.pair S (.pair (.constant tag) a)) .one

/-- Use the selected joint terminal witness in the actual fresh successor
matrix. Both derivations are in the same checked scope. -/
def jointFreshWitnessP : Program :=
  let S := ifst 0
  let M := ifst 1
  let s := ifst 2
  let T := ifst 3
  let Q := ifst 4
  let dT := ifst 5
  let dQ := isd 6
  let A := .plus (.pair (.constant 4) (.pair T Q)) .one
  let U := .ins A S
  let L := nodeI (.ins T U) 6 dT
  let R := nodeI (.ins Q U) 6 dQ
  let w := nodeI U 2 (.pair T (.pair Q (.pair L R)))
  nodeI S 5 (.pair M (.pair s w))

theorem jointFreshWitnessP_primrec : Primrec (Native.run jointFreshWitnessP) := Native.run_primrec _

theorem jointFreshWitnessGenericP_checked (M : FInst V 1) (s : TInst V) (T Q : FInst V 0)
    (S dT dQ : V) (hS : IsFormulaSet ℒₒᵣ S)
    (hF : (∃' M : FInst V 0).val ∈ S)
    (hT : PA.DerivationOf dT (insert T.val S))
    (hQ : PA.DerivationOf dQ (insert Q.val S))
    (eM : substs1 ℒₒᵣ s.val M.val = T.val ^⋏ Q.val) :
    PA.DerivationOf (jointFreshWitnessP.eval ⟪S,M.val,s.val,T.val,Q.val,dT,dQ⟫) S := by
  let W := insert (T.val ^⋏ Q.val) S
  let l := wkRule (insert T.val W) dT
  let r₀ := wkRule (insert Q.val W) dQ
  let w := andIntro W T.val Q.val l r₀
  have hTv := T.isSemiformula_zero
  have hQv := Q.isSemiformula_zero
  have hW : IsFormulaSet ℒₒᵣ W := by simp [W,hS,hTv,hQv]
  have hiT : fstIdx dT ⊆ insert T.val W := by
    rw [hT.1]
    intro v hv
    simp [W] at hv ⊢
    tauto
  have hiQ : fstIdx dQ ⊆ insert Q.val W := by
    rw [hQ.1]
    intro v hv
    simp [W] at hv ⊢
    tauto
  have hl : PA.DerivationOf l (insert T.val W) := ⟨by simp [l],
    Theory.Derivation.wkRule (by simp [hTv,hW]) hiT ⟨rfl,hT.2⟩⟩
  have hr : PA.DerivationOf r₀ (insert Q.val W) := ⟨by simp [r₀],
    Theory.Derivation.wkRule (by simp [hQv,hW]) hiQ ⟨rfl,hQ.2⟩⟩
  have hw : PA.DerivationOf w W :=
    ⟨by simp [w],Theory.Derivation.andIntro (by simp [W]) hl hr⟩
  have hw' : PA.DerivationOf w (insert (substs1 ℒₒᵣ s.val M.val) S) := by rw [eM]; exact hw
  have H : PA.DerivationOf (exIntro S M.val s.val w) S :=
    ⟨by simp,Theory.Derivation.exIntro hF s.isSemiterm hw'⟩
  have e : jointFreshWitnessP.eval ⟪S,M.val,s.val,T.val,Q.val,dT,dQ⟫ =
      exIntro S M.val s.val w := by
    simp [jointFreshWitnessP,isd,ifst,nodeI,Program.eval_constant,qqAnd,W,l,r₀,w,wkRule,andIntro,exIntro]
  rw [e]
  exact H

end
end PropSnd.NumeralRule.NativeJointTerminal
