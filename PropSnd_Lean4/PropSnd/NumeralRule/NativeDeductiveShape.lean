import PropSnd.NumeralRule.NativeDeductiveTree
import PropSnd.NumeralRule.NativeOpenDeduction
import PropSnd.NumeralRule.NativeDeductionMonoShape
namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open PropSnd.Definability NativeFixedNormalize NativeDeductionMonoShape NativeOpenDeduction
open WitnessVectorBase PositiveHistory
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof

abbrev SG : Semisentence ℒₒᵣ 1 := normalFormula sentenceDef
abbrev IG : Semisentence ℒₒᵣ 3 := normalFormula vectorImpGraph
abbrev RG : Semisentence ℒₒᵣ 2 := normalFormula Internal.inRange
abbrev NT : Semisentence ℒₒᵣ 3 := normalFormula (Internal.terminal vectorNamedProvability)
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
def nu {n : ℕ} (x : V) : Tm V n :=
  ⟨successorNumeral x,(successorNumeral_closed x).isUTerm,
    (successorNumeral_closed x).bv.trans (zero_le _)⟩

@[simp] theorem nu_shift {n : ℕ} (x : V) : (nu (n:=n) x).shift = nu x := by
  apply Bootstrapping.Semiterm.ext
  exact successorNumeral_termShift x
@[simp] theorem nu_bShift {n : ℕ} (x : V) : (nu (n:=n) x).bShift = nu x := by
  apply Bootstrapping.Semiterm.ext
  exact successorNumeral_termBShift x
@[simp] theorem nu_subst {m n : ℕ} (x : V) (w : Bootstrapping.SemitermVec V ℒₒᵣ n m) :
    (nu x).subst w = nu x := by
  apply Bootstrapping.Semiterm.ext
  exact successorNumeral_termSubst x w.isSemitermVec

def tHole (K : V) : F V 2 := (⌜NT⌝ : F V 3).subst ![nu K,#'0,#'1]
def iHole (v : V) : F V 2 := (⌜IG⌝ : F V 3).subst ![#'0,nu v,#'1]

def sig (i K v : V) : Sig V where
  un
    | 0 => ⌜SG⌝
    | 1 => rankPayload i (concat K v)
    | _+2 => rankPayload i K
  bin
    | 0 => iHole v
    | 1 => tHole (concat K v)
    | 2 => tHole K
    | _+3 => ⌜RG⌝
  hu := by
    rintro (_ | _ | j)
    · exact quote_shift_fixed _
    · exact rankPayload_shift _ _
    · exact rankPayload_shift _ _
  hb := by
    rintro (_ | _ | _ | j)
    · simp [iHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]
    · simp [tHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]
    · simp [tHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]
    · exact quote_shift_fixed _

theorem read_mono (i K v : V) :
    (Pat.out (sig i K v) Pat.mono).val = NativeDeductionRangeMonotone.monoTarget i K (concat K v) := by
  simp [Pat.out,Pat.mono,Pat.read,Pat.read_arr,Pat.pred,sig,Pat.up]
  rfl

theorem read_old (i K v : V) :
    Pat.out (sig i K v) Pat.old = deductionTarget i K v := by
  have e : NativeProofNumeralSpecialize.SNum v = nu v := rfl
  simp [Pat.out,Pat.old,Pat.guarded,Pat.read,Pat.read_arr,Pat.read_equiv,Pat.pred,Pat.sent,Pat.impG,
    sig,Pat.up,iHole,deductionTarget,deductionBody,e,Bootstrapping.Semiformula.substs_substs]
  exact ⟨rfl,rfl⟩

theorem succ_shape (i K : V) :
    rankPayload (i+1) K =
      rankPayload i K ⋎ (∃' (openTerminal K ⋏ (∀' (openRange ➝ (rankPayload i K).subst ![#'0])))) := by
  apply Bootstrapping.Semiformula.ext
  exact openSuccessor_exact i K

theorem next_read {n : Nat} (η : ℕ → Tm V n) (x j : Nat)
    (A : Sig V) (i K : V) (hP : A.un j = rankPayload i K)
    (hT : A.bin j = tHole K) (hR : A.bin 3 = (⌜RG⌝ : F V 2)) :
    Pat.read A η (Pat.nextPred j x) = (rankPayload (i+1) K).subst ![η x] := by
  have e : NativeFixedNormalize.SNum K = nu K := rfl
  rw [succ_shape]
  simp [Pat.nextPred,Pat.read,Pat.pred,Pat.added,Pat.term,Pat.rng,Pat.read_arr,
    hP,hT,hR,tHole,Pat.up,openTerminal,openRange,e,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.SemitermVec.q]

theorem read_next (i K v : V) :
    Pat.out (sig i K v) Pat.next = deductionTarget (i+1) K v := by
  have e : NativeProofNumeralSpecialize.SNum v = nu v := rfl
  simp only [Pat.out,Pat.next,Pat.guarded,Pat.read,Pat.read_arr,Pat.read_equiv]
  rw [next_read _ 1 1 _ i (concat K v) rfl rfl rfl, next_read _ 0 2 _ i K rfl rfl rfl]
  simp [Pat.sent,Pat.impG,Pat.read,sig,Pat.up,iHole,deductionTarget,deductionBody,e,
    Bootstrapping.Semiformula.substs_substs]
  exact ⟨rfl,rfl⟩
end
end PropSnd.NumeralRule.NativeDeductive

