import TruthLib.EATermValues
import TruthLib.EATypedPrefix

/-! Evaluation of the paper's concrete typed token registry, over EA. The
assignment is a coded sequence, with out-of-range slots defaulting to zero
as in `znth`; it itself bounds all lookups. -/
namespace TruthLib.EATypedTermValues
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open Bounding
open TruthLib.EATypedPrefix

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def ops : EATermValues.Rows V where
  tag := tag
  left := left
  right := right
  leaf := fun s e i => znth e (name s i)
  tag_def := tag_locallyDelta0
  left_def := left_locallyDelta0
  right_def := right_locallyDelta0
  leaf_def := LocallyDelta0Function.znth.comp₂ (LocallyDelta0Function.var 1)
    (name_locallyDelta0.comp₂ (LocallyDelta0Function.var 0) (LocallyDelta0Function.var 2))

noncomputable def value (s e i : V) : V := EATermValues.value ops s e e i

theorem value_zero {s e i : V} (h : tag s i = 0) : value s e i = 0 :=
  EATermValues.value_zero ops h

theorem value_var {s e i : V} (h : tag s i = 1) : value s e i = znth e (name s i) :=
  EATermValues.value_leaf ops h (EA.znth_le e _)

theorem value_succ {s e i : V} (h : tag s i = 2) (hi : 0 < i) :
    value s e i = value s e (left s i)+1 :=
  EATermValues.value_succ ops h (left_lt (s := s) hi)

theorem value_add {s e i : V} (h : tag s i = 3) (hi : 0 < i)
    (he : 1 < endpoint s (left s i)) :
    value s e i = value s e (left s i)+value s e (right s i) :=
  EATermValues.value_add ops h (left_lt (s := s) hi) (right_lt hi he)

theorem value_mul {s e i : V} (h : tag s i = 4) (hi : 0 < i)
    (he : 1 < endpoint s (left s i)) :
    value s e i = value s e (left s i)*value s e (right s i) :=
  EATermValues.value_mul ops h (left_lt (s := s) hi) (right_lt hi he)

/-- One bounded evaluation table for all subterm rows of a concrete code. -/
theorem value_all_rows (s e m : V) :
    ∃ t < Exp.exp ⟪m, EAStrings.valueBound e (m+1)+1⟫,
      Seq t ∧ lh t = m ∧ ∀ i < m,
        znth t i = value s e i ∧ znth t i ≤ EAStrings.valueBound e m := by
  obtain ⟨t,ht,hseq,hl,h⟩ := EATermValues.value_table_elementary_code ops s e e m
  exact ⟨t,ht,hseq,hl,fun i hi => ⟨h i hi, (h i hi).symm ▸
    (EATermValues.value_le ops s e e i).trans
      (EATermValues.valueBound_mono e (lt_iff_succ_le.mp hi))⟩⟩

end TruthLib.EATypedTermValues
