import PropSnd.NumeralRule.NativeD3Transfer

/-! Matching the finite analytic derivation, including its eigenvariable
shifts, to the exact internal arithmetic formulas. -/
namespace PropSnd.NumeralRule.NativeD3PR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram NativeDeductive
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open PropSnd.Arithmetic.Code PropSnd.Witness WitnessVectorBase PositiveHistory NativeFixedNormalize
open NativeDeductionMonoShape
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof
open private slots1 slots2 slots3 from PropSnd.NumeralRule.NativeDeductivePackShape
open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

private theorem slots4 {n m : ℕ} (φ : Semisentence ℒₒᵣ 4) (a b c d : ClosedSemiterm ℒₒᵣ n)
    (w : Bootstrapping.SemitermVec V ℒₒᵣ n m) :
    (⌜φ ⇜ ![a,b,c,d]⌝ : F V n).subst w =
      (⌜φ⌝ : F V 4).subst ![(⌜a⌝ : Tm V n).subst w,(⌜b⌝ : Tm V n).subst w,
        (⌜c⌝ : Tm V n).subst w,(⌜d⌝ : Tm V n).subst w] := by
  rw [quoteSubst,Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  congr 1
  funext i; fin_cases i <;> rfl

def atHole (i K : V) : F V 2 := (⌜AG⌝ : F V 4).subst ![#'0,nu i,nu K,#'1]
def hcHole (K : V) : F V 2 := (⌜HC⌝ : F V 3).subst ![nu K,#'0,#'1]

def sign (i K : V) : Sig V where
  un _ := rankPayload i K
  bin
    | 0 => atHole i K
    | 1 => atHole (i+1) K
    | 2 => tHole K
    | 3 => ⌜RG⌝
    | _+4 => hcHole K
  hu := by intro; exact rankPayload_shift _ _
  hb := by
    rintro (_ | _ | _ | _ | j)
    · simp [atHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]
    · simp [atHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]
    · simp [tHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]
    · exact quote_shift_fixed _
    · simp [hcHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]

def introBody (i K : V) : F V 2 :=
  (⌜HC⌝ : F V 3).subst ![nu K,#'1,#'0] ➝
    (rankPayload i K).subst ![#'1] ➝ (rankPayload i K).subst ![#'0]
def closure (i K : V) : Form V := ∀' ∀' introBody i K

theorem closure_exact (i K : V) : Pat.out (sign i K) consP = closure i K := by
  simp [Pat.out,consP,h,Pat.pred,Pat.read,Pat.read_arr,sign,hcHole,Pat.up,
    closure,introBody,Bootstrapping.Semiformula.substs_substs]

theorem prior_exact (i K : V) : Pat.out (sign i K) priorP = d3Open i K := by
  have e (x : V) : SNum x = nu x := rfl
  simp [Pat.out,priorP,g,Pat.pred,Pat.read,Pat.read_arr,sign,atHole,Pat.up,
    d3Open,d3OpenBody,e,Bootstrapping.Semiformula.substs_substs]
  exact ⟨rfl,rfl⟩

theorem next_exact (i K : V) : Pat.out (sign i K) nextP = d3Open (i+1) K := by
  have e (x : V) : SNum x = nu x := rfl
  simp only [Pat.out,nextP,Pat.read,Pat.read_arr]
  rw [next_read _ 1 2 _ i K rfl rfl rfl,next_read _ 0 2 _ i K rfl rfl rfl]
  simp [g,Pat.read,sign,atHole,Pat.up,d3Open,d3OpenBody,e,
    Bootstrapping.Semiformula.substs_substs]
  exact ⟨rfl,rfl⟩

def transferTarget (i K : V) : Form V :=
  (⌜transferMatrix⌝ : F V 2).subst ![nu K,nu i]

open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic in
set_option maxHeartbeats 3600000 in
theorem transfer_exact (i K : V) : transferTarget i K = Pat.out (sign i K) transferP := by
  have es : ((⌜(‘(#3 + 1)’ : ClosedSemiterm ℒₒᵣ 4)⌝ : Tm V 4).subst
      (![#'0,#'1,nu K,nu i] : Bootstrapping.SemitermVec V ℒₒᵣ 4 2)) = nu (i+1) := by
    simp
    apply Bootstrapping.Semiterm.ext
    simp [nu,qqAdd]
  simp at es
  simp only [transferTarget,transferMatrix,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,Bootstrapping.Semiformula.substs_imp,
    Bootstrapping.Semiformula.substs_all,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_and,slots2,slots3,slots4]
  simp [Pat.out,transferP,inheritP,pullP,freshP,h,g,Pat.term,Pat.rng,Pat.read,Pat.read_arr,
    sign,Pat.up,atHole,hcHole,tHole,Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.SemitermVec.q,es]

end
end PropSnd.NumeralRule.NativeD3PR
