import PropSnd.NumeralRule.NativeNegativeTree
import PropSnd.NumeralRule.NativeNegativePack
import PropSnd.NumeralRule.NativeDeductivePackShape
import PropSnd.NumeralRule.NativeOpenRankAndCode

/-! Realization of the fixed successor derivation. All six formulas are
identified *as syntax*, including the two bound variables of STEP. -/
namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open PropSnd.Definability NativeDeductionMonoShape WitnessVectorBase PositiveHistory
open NativeDeductive (F Form SG NT RG nu tHole)
open NativeD1Wire (negAtGraph)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof

def nHole (i K : V) : F V 2 := (⌜negAtGraph⌝ : F V 4).subst ![#'0,nu i,nu K,#'1]
def lHole (K : V) : F V 2 := (⌜NativeD2Literal.link⌝ : F V 3).subst ![nu K,#'0,#'1]

def sig (i K : V) : Sig V where
  un
    | 0 => ⌜SG⌝
    | 1 => rankPayload i K
    | 2 => rankPayload (i+1) K
    | _+3 => rankPayload 1 K
  bin
    | 0 => nHole i K
    | 1 => nHole (i+1) K
    | 2 => tHole K
    | 3 => ⌜RG⌝
    | _+4 => lHole K
  tri _ := ⌜JA⌝
  hu := by
    rintro (_ | _ | _ | j)
    · exact quote_shift_fixed _
    · exact rankPayload_shift _ _
    · exact rankPayload_shift _ _
    · exact rankPayload_shift _ _
  hb := by
    rintro (_ | _ | _ | _ | j)
    · simp [nHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]
    · simp [nHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]
    · simp [tHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]
    · exact quote_shift_fixed _
    · simp [lHole,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]
  ht _ := quote_shift_fixed _

def bodyF (i K : V) : F V 2 :=
  (⌜SG⌝ : F V 1).subst ![#'1] ➝ nHole i K ➝
     ∼((rankPayload i K).subst ![#'1]) ➝ (rankPayload (i+1) K).subst ![#'0]

def statement (i K : V) : Form V := ∀' ∀' bodyF i K

theorem read_old (i K : V) : Pat.out (sig i K) Pat.old = statement i K := by
  simp [Pat.out,Pat.old,Pat.liftAt,Pat.read,Pat.read_arr,Pat.read_dual,Pat.S,Pat.N,Pat.P,Pat.Q,
    sig,Pat.up,nHole,statement,bodyF,Bootstrapping.Semiformula.substs_substs]

theorem read_suc {n : Nat} (η : ℕ → Tm V n) (x : Nat) (r : Nat → Pat)
    (A : Sig V) (i K : V) (hP : ∀ {k} (ρ : ℕ → Tm V k) (u : Nat),
       Pat.read A ρ (r u) = (rankPayload i K).subst ![ρ u])
    (hT : A.bin 2 = tHole K) (hR : A.bin 3 = (⌜RG⌝ : F V 2)) :
    Pat.read A η (Pat.suc r x) = (rankPayload (i+1) K).subst ![η x] := by
  have e : NativeFixedNormalize.SNum K = nu K := rfl
  rw [NativeDeductive.succ_shape]
  simp [Pat.suc,Pat.read,Pat.T,Pat.R,Pat.read_arr,hP,hT,hR,tHole,Pat.up,openTerminal,
    openRange,e,Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q]

theorem read_next (i K : V) : Pat.out (sig i K) Pat.next = statement (i+1) K := by
  simp only [Pat.out,Pat.next,Pat.liftAt,Pat.read,Pat.read_arr,Pat.read_dual]
  rw [read_suc _ 1 Pat.P _ i K (fun _ _ => rfl) rfl rfl,
      read_suc _ 0 Pat.Q _ (i+1) K (fun _ _ => rfl) rfl rfl]
  simp [Pat.S,Pat.U,Pat.read,sig,Pat.up,nHole,statement,bodyF,
    Bootstrapping.Semiformula.substs_substs]

theorem read_mono (i K : V) :
    Pat.out (sig i K) Pat.mono = (∀' (rankPayload 1 K ➝ rankPayload (i+1) K)) := by
  simp [Pat.out,Pat.mono,Pat.H,Pat.Q,Pat.read,Pat.read_arr,sig,Pat.up]

theorem read_join (i K : V) :
    Pat.out (sig i K) Pat.join = openRankAnd (i+1) K := by
  simp [Pat.out,Pat.join,Pat.J,Pat.S,Pat.Q,Pat.read,Pat.read_arr,sig,Pat.up,
    openRankAnd,openRankAndBody,rankPayload,SG,JA]

theorem read_link (i K : V) :
    Pat.out (sig i K) Pat.link = NativeD2Literal.conseq (i+1) K := by
  have e : NativeFixedNormalize.SNum K = nu K := rfl
  simp [Pat.out,Pat.link,Pat.L,Pat.Q,Pat.read,Pat.read_arr,sig,Pat.up,lHole,
    NativeD2Literal.conseq,NativeD2Literal.conseqBody,e,Bootstrapping.Semiformula.substs_substs]

end
end PropSnd.NumeralRule.NativeNegative
