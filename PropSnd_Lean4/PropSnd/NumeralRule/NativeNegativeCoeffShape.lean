import PropSnd.NumeralRule.NativeNegativeShape

namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NativeDeductionMonoShape WitnessVectorBase PositiveHistory
open NativeDeductive (F Form SG NT RG nu tHole)
open NativeD1Wire (negAtGraph)
open NativeVectorNegativeSeed (rawVectorOne vectorOne_open)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
open private slots1 slots2 slots3 from PropSnd.NumeralRule.NativeDeductivePackShape
open private slots4 from PropSnd.NumeralRule.NativeD3Shape
open private vectorZero_open from PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero
open private W0 from PropSnd.NumeralRule.NativeVectorNegativeSeed

theorem rank_0 (K : V) :
    rankPayload 0 K = (⌜V0⌝ : F V 2).subst ![nu K,#'0] := by
  have e : NativeFixedNormalize.SNum K = nu K := rfl
  unfold rankPayload
  rw [vectorZero_open,e,NativeDeductive.nu_bShift]

theorem rank_1 (K : V) :
    rankPayload 1 K = (⌜rawVectorOne⌝ : F V 2).subst ![nu K,#'0] := by
  have e : NativeFixedNormalize.SNum K = nu K := rfl
  unfold rankPayload
  rw [vectorOne_open,W0,e,NativeDeductive.nu_bShift]

theorem initial_exact (K : V) : (⌜initialMatrix⌝ : F V 1).subst ![nu K] = statement 0 K := by
  have e : (𝕹 0 : Tm V 2) = nu 0 := by
    apply Bootstrapping.Semiterm.ext
    simp [nu]
  simp only [initialMatrix,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.neg,Bootstrapping.Semiformula.substs_imp,
    Bootstrapping.Semiformula.substs_all,Bootstrapping.Semiformula.substs_neg,slots1,slots2,slots4]
  simp [statement,bodyF,nHole,rank_0,rank_1,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.SemitermVec.q,e]

def packTarget (i K : V) : Form V :=
  (⌜packMatrix⌝ : F V 2).subst ![nu K,nu i]

set_option maxHeartbeats 5200000 in
theorem pack_exact (i K : V) : packTarget i K = Pat.out (sig i K) Pat.pack := by
  have es : ((⌜(‘(#3 + 1)’ : ClosedSemiterm ℒₒᵣ 4)⌝ : Tm V 4).subst
      (![#'0,#'1,nu K,nu i] : Bootstrapping.SemitermVec V ℒₒᵣ 4 2)) = nu (i+1) := by
    simp
    apply Bootstrapping.Semiterm.ext
    simp [nu,qqAdd]
  simp at es
  simp only [packTarget,packMatrix,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,LCWQIsoGödelQuote.or,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_all,
    Bootstrapping.Semiformula.substs_ex,Bootstrapping.Semiformula.substs_and,
    Bootstrapping.Semiformula.substs_or,slots1,slots2,slots3,slots4]
  simp [Pat.out,Pat.pack,Pat.rows,Pat.leftRow,Pat.rightRow,Pat.endRow,
    Pat.S,Pat.U,Pat.N,Pat.J,Pat.L,Pat.H,Pat.T,Pat.R,Pat.read,Pat.read_arr,
    sig,Pat.up,nHole,lHole,tHole,rank_1,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.SemitermVec.q,es]

end
end PropSnd.NumeralRule.NativeNegative
