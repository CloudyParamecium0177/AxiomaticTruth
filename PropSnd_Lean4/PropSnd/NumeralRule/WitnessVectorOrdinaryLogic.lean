import PropSnd.NumeralRule.WitnessVectorDeduction
import PropSnd.NumeralRule.NativeVacuousContext
import PropSnd.NumeralRule.NamedFormulaInstantiate

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1200000

open private SeqProof seqEM seqOr seqAll seqEx from PropSnd.NumeralRule.NativeQuantifierTranspose

/-- Two genuine native sequent derivations of the quantified projections.
The proof opens the universal goal at a fresh native variable, then uses
that same variable to instantiate the negated quantified conjunction. -/
theorem forallAndProjection (K m n : V) (hm : IsSemiformula ℒₒᵣ 1 m)
    (hn : IsSemiformula ℒₒᵣ 1 n) (b : Bool) :
    FinitePAProof.Provable K (neg ℒₒᵣ (^∀ (m ^⋏ n)) ^⋎ (^∀ (if b then m else n))) := by
  let a := if b then m else n
  let A := (^∀ (m ^⋏ n) : V)
  let B := (^∀ a : V)
  let N := neg ℒₒᵣ A
  let Z := (N ^⋎ B)
  let S : V := {Z}
  let R := insert N (insert B S)
  let f := free ℒₒᵣ a
  let E := insert f (setShift ℒₒᵣ R)
  let fm := free ℒₒᵣ m
  let fn := free ℒₒᵣ n
  let P := neg ℒₒᵣ fm
  let Q := neg ℒₒᵣ fn
  let D := insert (P ^⋎ Q) E
  let H := insert P (insert Q D)
  have ha : IsSemiformula ℒₒᵣ 1 a := by cases b <;> assumption
  have hA : IsFormula ℒₒᵣ A := by simp [A,hm,hn]
  have hB : IsFormula ℒₒᵣ B := by simp [B,ha]
  have hN : IsFormula ℒₒᵣ N := hA.neg
  have hZ : IsFormula ℒₒᵣ Z := by simp [Z,hN,hB]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hZ]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,hN,hB,hS]
  have hf : IsFormula ℒₒᵣ f := ha.free
  have hE : IsFormulaSet ℒₒᵣ E := by simp [E,hf,hR]
  have hP : IsFormula ℒₒᵣ P := hm.free.neg
  have hQ : IsFormula ℒₒᵣ Q := hn.free.neg
  have hD : IsFormulaSet ℒₒᵣ D := by simp [D,hE,hP,hQ]
  have hH : IsFormulaSet ℒₒᵣ H := by simp [H,hD,hP,hQ]
  have hf_mem : f ∈ H := by simp [H,D,E]
  have hn_mem : neg ℒₒᵣ f ∈ H := by
    cases b <;> simp [f,a,H,P,Q,fm,fn]
  have hEM := seqEM (K:=K) hH hf_mem hn_mem
  have hDisj := seqOr (K:=K) hD (show P ^⋎ Q ∈ D by simp [D]) hEM
  let C := neg ℒₒᵣ (m ^⋏ n)
  have hc : IsSemiformula ℒₒᵣ 1 C := by simp [C,hm,hn]
  have eqN : N = ^∃ C := by simp [N,A,C,hm.isUFormula,hn.isUFormula]
  have hEN : (^∃ (shift ℒₒᵣ C)) ∈ E := by
    have h0 : N ∈ R := by simp [R]
    have h := (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨N,h0,rfl⟩
    rw [eqN,shift_ex hc.isUFormula] at h
    simp [E,h]
  have hI : substs1 ℒₒᵣ (^&0) (shift ℒₒᵣ C) = P ^⋎ Q := by
    have hh : IsSemiformula ℒₒᵣ 1 (m ^⋏ n) := by simp [hm,hn]
    have hv : IsSemitermVec ℒₒᵣ (1:V) 0 (?[ (^&0 : V) ]) := by simp
    unfold C
    rw [shift_neg hh,shift_and hm.isUFormula hn.isUFormula]
    unfold substs1
    rw [substs_neg (by simp [hm.shift,hn.shift]) hv,
      substs_and hm.shift.isUFormula hn.shift.isUFormula]
    change neg ℒₒᵣ (fm ^⋏ fn) = P ^⋎ Q
    exact neg_and hm.free.isUFormula hn.free.isUFormula
  have HEx : SeqProof K (exIntro E (shift ℒₒᵣ C) (^&0) (orIntro D P Q (axL H f))) E := by
    apply seqEx hE hEN (by simp)
    rw [hI]
    exact hDisj
  have hAll := seqAll (K:=K) hR (show (^∀ a) ∈ R by simp [R,B]) HEx
  exact ⟨_,seqOr hS (show N ^⋎ B ∈ S by simp [Z,S]) hAll⟩

end
end PropSnd.NumeralRule.WitnessVectorBase
