import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.EA.Bit
import Concatenation.ToFoundation.Arithmetic.BijectiveBinary
import Foundation.FirstOrder.Arithmetic.Basic.Model

/-! Leading-one bit strings for the prefix-string coding of paper III, Theorem 4.
The empty string is 1. A field of width `n` and payload `x < 2^n` has code
`2^n + x`, so leading zeroes in the payload survive. Subtracting 1 converts
this encoding to Concatenation's bijective binary numerals. Widths, payloads,
and row indices below are elements of an arbitrary model of EA. -/

namespace TruthLib.EAStrings

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- The binary digits following the leading 1 have the specified width. -/
noncomputable def block (width payload : V) : V := Exp.exp width + payload

/-- Only positive numbers encode strings. We totalize the operation on numbers
using truncated predecessors; all string laws below state their domains. -/
noncomputable def append (x y : V) : V := binaryAppend (x - 1) (y - 1) + 1

theorem append_pos (x y : V) : 0 < append x y :=
  lt_of_le_of_lt zero_le (lt_add_one _)

theorem block_pos (n x : V) : 0 < block n x :=
  lt_of_lt_of_le (EA.exp_pos _) le_self_add

theorem log_block {n x : V} (hx : x < Exp.exp n) : log (block n x) = n := by
  simpa [block] using
    (log_mul_pow2_add_of_lt (a := (1 : V)) (by simp) (EA.exp_pow2 n) hx)

theorem scale_eq (x : V) : lengthPow2 x = Exp.exp (log (x + 1)) := by
  have pos : 0 < x + 1 := lt_of_le_of_lt zero_le (lt_add_one x)
  exact lengthPow2_eq_of (EA.exp_pow2 _) (EA.exp_log_le_self pos)
    (EA.lt_two_mul_exponential_log pos)

@[simp] theorem append_succ (x y : V) :
    append (x + 1) (y + 1) = binaryAppend x y + 1 := by simp [append]

theorem append_assoc {x y z : V} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    append (append x y) z = append x (append y z) := by
  obtain ⟨_, rfl⟩ := eq_succ_of_pos hx
  obtain ⟨_, rfl⟩ := eq_succ_of_pos hy
  obtain ⟨_, rfl⟩ := eq_succ_of_pos hz
  simp [binaryAppend_assoc]

theorem one_append {x : V} (hx : 0 < x) : append 1 x = x := by
  obtain ⟨_, rfl⟩ := eq_succ_of_pos hx
  simp [append]

theorem append_one {x : V} (hx : 0 < x) : append x 1 = x := by
  obtain ⟨_, rfl⟩ := eq_succ_of_pos hx
  simp [append]

theorem log_append {x y : V} (hx : 0 < x) (hy : 0 < y) :
    log (append x y) = log x + log y := by
  obtain ⟨a, rfl⟩ := eq_succ_of_pos hx
  obtain ⟨b, rfl⟩ := eq_succ_of_pos hy
  apply EA.exp_inj
  rw [append_succ, EA.exp_add, ← scale_eq, ← scale_eq, ← scale_eq, lengthPow2_binaryAppend]

/-- The exact strict bound on a coded string with the indicated width. -/
theorem code_lt {x : V} (hx : 0 < x) :
    x < Exp.exp (log x + 1) := by
  rw [EA.exp_succ]
  exact EA.lt_two_mul_exponential_log hx

/-- Appending a padded field shifts the existing word by its prescribed
width, including any zeroes before the first nonzero payload digit. -/
theorem append_block {x p n : V} (hx : 0 < x) (hp : p < Exp.exp n) :
    append x (block n p) = x * Exp.exp n + p := by
  obtain ⟨a, rfl⟩ := eq_succ_of_pos hx
  obtain ⟨b, hb⟩ := eq_succ_of_pos (block_pos n p)
  rw [hb, append_succ, binaryAppend, scale_eq, ← hb, log_block hp, add_assoc, ← hb]
  unfold block
  ring

/-- An additional padded row preserves the width invariant for a packed
table. The row width and the number of preceding rows can be nonstandard. -/
theorem append_row {table rows width payload : V} (ht : 0 < table)
    (hw : log table = width * rows) (hp : payload < Exp.exp width) :
    let out := append table (block width payload)
    log out = width * (rows + 1) ∧ out < Exp.exp (width * (rows + 1) + 1) := by
  dsimp only
  have h : log (append table (block width payload)) = width * (rows + 1) := by
    rw [log_append ht (block_pos ..), hw, log_block hp]
    ring
  exact ⟨h, by simpa only [h] using code_lt (append_pos table (block width payload))⟩

/-- The leading 1 does not change any of the lower bits of the payload. -/
theorem bit_block {n x i : V} (hx : x < Exp.exp n) (hi : i < n) :
    i ∈ block n x ↔ i ∈ x := by
  have absent : n ∉ x := fun h => (EA.exp_le_of_mem h).not_gt hx
  have h : block n x = insert n x := by
    simp [EA.insert_eq, EA.bitInsert, absent, block, add_comm]
  rw [h, EA.mem_bitInsert_iff]
  simp [hi.ne]

/-- In any EA model, a bounded arithmetic bit test on a rectangular table of
internal dimensions can be stored in one leading-one word. Bits are numbered
from the right, with row `r` occupying positions `r * width + j`. -/
theorem packedTable {P : V → Prop} (hP : 𝚺ᴬ₀.DefinablePred P) (rows width : V) :
    ∃ t : V, 0 < t ∧ log t = rows * width ∧ t < Exp.exp (rows * width + 1) ∧
      ∀ r < rows, ∀ j < width, (r * width + j ∈ t ↔ P (r * width + j)) := by
  obtain ⟨p, hp, hbits⟩ := EA.finset_comprehension hP (rows * width)
  have hw := log_block hp
  use block (rows * width) p
  refine ⟨block_pos .., hw, by simpa only [hw] using code_lt (block_pos (rows * width) p), ?_⟩
  intro r hr j hj
  have hi : r * width + j < rows * width := calc
    r * width + j < r * width + width := add_lt_add_right hj _
    _ = (r + 1) * width := by ring
    _ ≤ rows * width := mul_le_mul_right (lt_iff_succ_le.mp hr)
  exact (bit_block hp hi).trans (hbits _ hi)

/-- The two offset equations identify the convention for padding an input
row. Appending one zero bit doubles the old code, appending one one bit
doubles it and adds one. -/
theorem append_digits {x : V} (hx : 0 < x) :
    append x 2 = 2 * x ∧ append x 3 = 2 * x + 1 := by
  constructor
  · have h := append_block (n := (1 : V)) (p := 0) hx (by simp)
    simpa [block, mul_comm] using h
  · have h := append_block (n := (1 : V)) (p := 1) hx (by simp)
    simpa [block, mul_comm, two_add_one_eq_three] using h

/-- A fixed-height exponential majorant for intermediate term values, using
the EA power-of-two function. Its second argument counts successive levels
of the evaluation table. -/
noncomputable def valueBound (input level : V) : V :=
  Exp.exp ((input + 1) * Exp.exp level)

theorem input_lt_valueBound (input : V) : input < valueBound input 0 := by
  simpa [valueBound] using lt_trans (lt_add_one input) (EA.lt_exp (input + 1))

theorem valueBound_succ (input level : V) :
    valueBound input (level + 1) = valueBound input level * valueBound input level := by
  unfold valueBound
  rw [EA.exp_succ]
  rw [← EA.exp_add]
  congr 1
  ring

private theorem two_le_valueBound (input level : V) : 2 ≤ valueBound input level := by
  rw [valueBound, ← EA.exp_one]
  apply EA.exp_monotone_le.mpr
  exact pos_iff_one_le.mp (mul_pos (zero_le.trans_lt (lt_add_one input)) (EA.exp_pos level))

/-- Every term constructor used by the manuscript preserves the next row
bound. Both operand values and the level may be nonstandard. -/
theorem valueBound_step {input level x y : V}
    (hx : x ≤ valueBound input level) (hy : y ≤ valueBound input level) :
    x + 1 ≤ valueBound input (level + 1) ∧
    x + y ≤ valueBound input (level + 1) ∧ x * y ≤ valueBound input (level + 1) := by
  rw [valueBound_succ]
  have h₂ := two_le_valueBound input level
  have hsum : valueBound input level + valueBound input level ≤
      valueBound input level * valueBound input level := by
    rw [← two_mul]
    exact mul_le_mul_right h₂
  exact ⟨(add_le_add hx (le_trans (by simp) h₂)).trans hsum,
    (add_le_add hx hy).trans hsum, mul_le_mul' hx hy⟩

/-- A bounded arithmetic graph on positive input codes, with the empty string
represented by 1. The three predecessor variables are all bounded. -/
def appendGraph : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “z x y. ∃ a < x, ∃ b < y, ∃ c < z,
    x = a + 1 ∧ y = b + 1 ∧ z = c + 1 ∧ !binaryAppendDef c a b”

@[simp] theorem eval_appendGraph (v : Fin 3 → V) :
    V ⊧/v appendGraph.val ↔ 0 < v 1 ∧ 0 < v 2 ∧ v 0 = append (v 1) (v 2) := by
  have read : V ⊧/v appendGraph.val ↔
      ∃ a < v 1, ∃ b < v 2, ∃ c < v 0,
        v 1 = a + 1 ∧ v 2 = b + 1 ∧ v 0 = c + 1 ∧ c = binaryAppend a b := by
    simp [appendGraph, binaryAppend_defined.iff]
  rw [read]
  constructor
  · rintro ⟨a, ha, b, hb, c, _, hx, hy, hz, rfl⟩
    refine ⟨zero_le.trans_lt ha, zero_le.trans_lt hb, ?_⟩
    rw [hx, hy, append_succ, hz]
  · rintro ⟨hx, hy, hz⟩
    obtain ⟨a, ha⟩ := eq_succ_of_pos hx
    obtain ⟨b, hb⟩ := eq_succ_of_pos hy
    rw [ha, hb, append_succ] at hz
    exact ⟨a, by rw [ha]; exact lt_add_one _, b, by rw [hb]; exact lt_add_one _,
      binaryAppend a b, by rw [hz]; exact lt_add_one _, ha, hb, hz, rfl⟩

/-- Every pair of positive codes, including the empty word, has exactly one
concatenation as a theorem of the object theory EA. -/
def appendTotal : ArithmeticSentence :=
  “∀ x y, 0 < x → 0 < y → ∃ z, !appendGraph z x y ∧ ∀ t, !appendGraph t x y → t = z”

theorem ea_proves_appendTotal : 𝗘𝗔 ⊢ appendTotal := by
  apply Arithmetic.complete.{0}
  intro M _ hM
  have : M↓[ℒₒᵣ] ⊧* 𝗘𝗔 := hM
  simp [appendTotal, models_iff]
  exact fun _ _ hx hy => ⟨hx, hy⟩

end TruthLib.EAStrings
