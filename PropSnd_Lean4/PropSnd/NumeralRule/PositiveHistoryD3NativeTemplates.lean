import PropSnd.NumeralRule.PositiveHistoryD3WitnessTotal
import PropSnd.NumeralRule.PositiveHistoryD3OpenApply

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)

def d3RangeNative (m v : Tm V) : F V 0 :=
  (⌜normalFormula Internal.inRange⌝ : F V 2).subst ![m,v]

def d3WitnessNative (i K : V) (m n : Tm V) : F V 0 :=
  (⌜normalFormula d3WitnessGraph⌝ : F V 4).subst ![n,SNum i,SNum K,m]

def d3AtSuccNative (i K : V) (p q : Tm V) : F V 0 :=
  (⌜normalFormula d3AtSuccGraph⌝ : F V 4).subst ![q,SNum i,SNum K,p]

def d3LookupBody (i K : V) (m v : Tm V) : F V 3 :=
  let rM := m.bShift.bShift.bShift
  let rV := v.bShift.bShift.bShift
  let rI := (SNum i).bShift.bShift.bShift
  let rK := (SNum K).bShift.bShift.bShift
  (⌜normalFormula Internal.inRange⌝ : F V 2).subst ![rM,#'2] ⋏
  (⌜normalFormula d3AtGraph⌝ : F V 4).subst ![#'1,rI,rK,#'2] ⋏
  (⌜normalFormula vectorImpGraph⌝ : F V 3).subst ![#'0,#'1,rV] ⋏
  (⌜normalFormula sentenceDef⌝ : F V 1).subst ![rV] ⋏
  (⌜normalFormula vectorNamedProvability⌝ : F V 2).subst ![rK,#'0]

def d3LookupOutput (i K : V) (m v : Tm V) : F V 0 := ∃' ∃' ∃' d3LookupBody i K m v

def d3WitnessBody (i K : V) (m q : Tm V) : F V 1 :=
  (⌜normalFormula d3WitnessGraph⌝ : F V 4).subst
    ![#'0,(SNum i).bShift,(SNum K).bShift,m.bShift] ⋏
  (⌜normalFormula (Internal.terminal vectorNamedProvability)⌝ : F V 3).subst
    ![(SNum K).bShift,q.bShift,#'0]

def d3WitnessOutput (i K : V) (m q : Tm V) : F V 0 := ∃' d3WitnessBody i K m q

end
end PropSnd.NumeralRule.PositiveHistory
