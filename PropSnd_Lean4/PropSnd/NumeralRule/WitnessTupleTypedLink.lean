import PropSnd.NumeralRule.WitnessTupleTypedPrepend
import Foundation.FirstOrder.Bootstrapping.DerivabilityCondition.EquationalTheory

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped LO.FirstOrder.Arithmetic
open Entailment Entailment.FiniteContext
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1100000
local instance paTupleTypedLink : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
local instance eqTupleTypedLink : (𝗘𝗤 : ArithmeticTheory) ⪯ 𝗣𝗔 :=
  Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
set_option quotPrecheck false in
local notation "𝓣" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
open private ctxExElim ctxExIntro from PropSnd.NumeralRule.WitnessTupleTypedPrepend

def tupleLinkBody (M : F V 1) : F V 2 := (#'0 ≐ #'1) ⋏ M.subst ![#'0]
def tupleLink (M : F V 1) : F V 0 := ∃' ∃' tupleLinkBody M

theorem typed_tuple_link {M : F V 1} (hm : M.shift=M) :
    𝓣 ⊢ (∃' M) ➝ tupleLink M := by
  classical
  apply deduct'!
  have hC : (tupleLink M).shift = tupleLink M := by
    simp [tupleLink,tupleLinkBody,Bootstrapping.Semiformula.shift_substs,hm]
  apply ctxExElim hC (M:=M) (by exact by_axm₀!)
  let a : Bootstrapping.Semiterm V ℒₒᵣ 0 := &'0
  have eFree : M.free = M.subst ![a] := by simp [Bootstrapping.Semiformula.free,hm,a]
  rw [eFree]
  simp only [List.map_cons,List.map_nil,Bootstrapping.Semiformula.shift_ex,hm]
  let B : F V 1 := ∃' tupleLinkBody M
  change _ ⊢[𝓣] ∃' B
  apply ctxExIntro B a
  let P : F V 1 := (tupleLinkBody M).subst ![#'0,a.bShift]
  have eP : B.subst ![a] = ∃' P := by simp [B,P,Bootstrapping.SemitermVec.q]
  rw [eP]
  apply ctxExIntro P a
  have eBody : P.subst ![a] = (a ≐ a) ⋏ M.subst ![a] := by
    simp [P,tupleLinkBody,Bootstrapping.Semiformula.substs_substs,a]
  rw [eBody]
  exact K!_intro (of'! (eq_refl 𝗣𝗔 a)) (by exact by_axm₀!)

end
end PropSnd.NumeralRule.WitnessTable
