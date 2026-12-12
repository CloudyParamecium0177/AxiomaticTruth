import TruthLib.EASuccessorNumeral
import TruthLib.EAFieldLexerGraph

/-! A single arithmetic graph for the actual unary numeral word. The
closed formula below does not choose a model-dependent local bound or
introduce exponentiation as a term symbol. -/
namespace TruthLib.EASuccessorNumeral
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EAFieldLexer

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem exp_four : Exp.exp (4 : V) = 16 := by
  have h : (4 : V) = 1+1+1+1 := by norm_num
  rw [h, EA.exp_add, EA.exp_add, EA.exp_add]
  simp
  norm_num

private theorem numeralWord_step_add (n : V) :
    numeralWord (n+1) = numeralWord n + 272*Exp.exp (4*n) := by
  let w := numeralWord n
  let b := Exp.exp (log w)
  have hw : 0 < w := numeralWord_pos n
  have hb : b ≤ w := exp_log_le_self hw
  have hsplit : b + (w-b) = w := add_tsub_self_of_le hb
  have hbval : b = 16*Exp.exp (4*n) := by
    unfold b w
    rw [numeralWord_width,mul_add,mul_one,EA.exp_add,exp_four,mul_comm]
  have hs : succWord V = 1+17 := by unfold succWord block; rw [exp_four]; norm_num
  rw [numeralWord_succ,append_eq_mul_payload succWord_pos hw,hs]
  change (1+17)*b + (w-b) = w + 272*Exp.exp (4*n)
  calc
    _ = (b+(w-b)) + 17*b := by ring
    _ = _ := by rw [hsplit,hbval]; ring

/-- Reading the prefix as hexadecimal gives the geometric progression
directly in every model of EA, by bounded induction. -/
theorem numeralWord_arithmetic (n : V) :
    15*numeralWord n + 32 = 272*Exp.exp (4*n) := by
  let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
  let L := LocallyDelta0Function.add.comp₂
    (LocallyDelta0Function.mul.comp₂ (.const 15) (numeralWord_local (V := V))) (.const 32)
  let R := LocallyDelta0Function.mul.comp₂ (.const 272)
    (LocallyDelta0Function.exp.comp₁ (LocallyDelta0Function.mul.comp₂ (.const 4) i))
  have hP : LocallyDelta0Pred (fun n : V =>
    15*numeralWord n + 32 = 272*Exp.exp (4*n)) := LocallyDelta0.eq L R
  apply LocallyDelta0Pred.succ_induction hP
  · rw [numeralWord_zero]
    unfold zeroWord block
    rw [exp_four]
    simp
    norm_num
  · intro i ih
    change 15*numeralWord i + 32 = 272*Exp.exp (4*i) at ih
    rw [numeralWord_step_add,show (4:V)*(i+1)=4*i+4 by ring,EA.exp_add,exp_four]
    calc
      _ = (15*numeralWord i + 32) + 15*(272*Exp.exp (4*i)) := by ring
      _ = _ := by rw [ih]; ring

def numeralWordGraph : ArithmeticSemisentence 2 :=
  “z n. ∃ q, !expDef q (4*n) ∧ 15*z+32 = 272*q”

theorem numeralWordGraph_spec (v : Fin 2 → V) :
    (V ⊧/v numeralWordGraph) ↔ v 0 = numeralWord (v 1) := by
  have read : (V ⊧/v numeralWordGraph) ↔
      15*v 0+32 = 272*Exp.exp (4*v 1) := by
    simp [numeralWordGraph,EA.exp_defined_deltaZero.iff,numeral_eq_natCast]
  rw [read,←numeralWord_arithmetic]
  constructor
  · intro h
    have h' := add_right_cancel h
    by_contra hc
    rcases lt_or_gt_of_ne hc with hlt | hlt
    · exact (mul_lt_mul_of_pos_left hlt (by exact_mod_cast (by decide : (0:ℕ)<15))).ne h'
    · exact (mul_lt_mul_of_pos_left hlt (by exact_mod_cast (by decide : (0:ℕ)<15))).ne h'.symm
  · intro h
    rw [h]

end TruthLib.EASuccessorNumeral
