import PropSnd.Arithmetic.Value
import PropSnd.Arithmetic.PrimitiveRecursive
import Foundation.FirstOrder.Bootstrapping.Syntax.Term.Functions

/-! Primitive recursive translation of each actual old arithmetic term
into the native Foundation term syntax. An old successor is represented
by addition of the native one constant. -/
namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code Program
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def nativeZero : V := ^func 0 (zeroIndex:V) 0
def nativeOne : V := ^func 0 (oneIndex:V) 0

private def funcP (arity idx terms : Program) : Program :=
  .plus (.pair (.constant 2) (.pair arity (.pair idx terms))) .one

private def adjoinP (h t : Program) : Program := .plus (.pair h t) .one

private def fvarP (v : Program) : Program := .plus (.pair .one v) .one

private def zeroP : Program := funcP .zero (.constant zeroIndex) .zero
private def oneP : Program := funcP .zero (.constant oneIndex) .zero
private def addP (a b : Program) : Program :=
  funcP (.constant 2) (.constant addIndex) (adjoinP a (adjoinP b .zero))
private def mulP (a b : Program) : Program :=
  funcP (.constant 2) (.constant mulIndex) (adjoinP a (adjoinP b .zero))

def encodeTermStep : Program :=
  let d := quot (minus k one) (constant 4)
  let m := modulo (minus k one) (constant 4)
  let l := entry acc (fst d)
  let r := entry acc (snd d)
  condEq k zero zeroP (condEq m zero (fvarP d) (condEq m one (addP (entry acc d) oneP)
    (condEq m (constant 2) (addP l r) (mulP l r))))

def encodeTermProgram : Program := byCode encodeTermStep arg zero

def encodeTerm (t : V) := encodeTermProgram.eval t

theorem encodeTerm_primrec : Primrec (Native.run encodeTermProgram) := Native.run_primrec _

private theorem prevEncodedTerm (n i : V) (h : i < n) : nth (tab encodeTermStep n (0:V)) i = encodeTerm i := by
  rw [tab_entry _ _ _ _ h]; simp [encodeTerm,encodeTermProgram,eval_below]

private theorem encodeTerm_eq (n : V) :
    encodeTerm n =
      let d := (n-1)/4
      let m := (n-1)%4
      let hist := tab encodeTermStep n (0:V)
      if n=0 then nativeZero else if m=0 then ^&d else if m=1 then qqAdd (nth hist d) nativeOne
      else if m=2 then qqAdd (nth hist (π₁ d)) (nth hist (π₂ d)) else qqMul (nth hist (π₁ d)) (nth hist (π₂ d)) := by
  unfold encodeTerm encodeTermProgram
  rw [eval_below]
  simp [encodeTermStep,k,acc,nativeZero,nativeOne,qqAdd,qqMul,qqFunc,qqFvar,funcP,adjoinP,adjoin_def,zeroP,oneP,addP,mulP,fvarP]

@[simp] theorem encode_zero : encodeTerm (0:V) = nativeZero := by rw [encodeTerm_eq]; simp

@[simp] theorem encode_variableTerm (v : V) : encodeTerm (variableTerm v) = ^&v := by
  have pos : 0 < variableTerm v := by
    apply lt_of_le_of_lt (zero_le v)
    simpa [variableTerm] using tag_lt v 1 (by decide)
  have ep : variableTerm v - 1 = v*4+(0:V) := by simp [variableTerm]
  have em : (variableTerm v - 1)%4 = (0:V) := by rw [ep]; simp
  rw [encodeTerm_eq]
  have ed : (variableTerm v - 1)/4 = v := by rw [ep]; simp
  simp [ed,em, ne_of_gt pos]

@[simp] theorem encode_succ (t : V) : encodeTerm (succ t) = qqAdd (encodeTerm t) nativeOne := by
  have pos : 0 < succ t := by
    apply lt_of_le_of_lt (zero_le t)
    simpa [succ] using tag_lt t 2 (by decide)
  have lt := tag_lt t 2 (by decide)
  have hl : t < succ t := lt
  have ep : succ t - 1 = t*4+(1:V) := by simpa using pred_tag t 1
  have ed : (succ t - 1)/4 = t := by rw [ep]; simpa using tag_div t 1 (by decide)
  have em : (succ t - 1)%4 = (1:V) := by rw [ep]; simp
  have hn0 : (1:V) ≠ 0 := by exact_mod_cast (by decide : (1:Nat) ≠ 0)
  rw [encodeTerm_eq]
  simp [ed, em, ne_of_gt pos, hn0, prevEncodedTerm _ _ hl]

@[simp] theorem encode_add (t u : V) : encodeTerm (add t u) = qqAdd (encodeTerm t) (encodeTerm u) := by
  have pos : 0 < add t u := by
    apply lt_of_le_of_lt (zero_le ⟪t,u⟫)
    simpa [add] using tag_lt ⟪t,u⟫ 3 (by decide)
  have lt := tag_lt ⟪t,u⟫ 3 (by decide)
  have hl : t < add t u := (le_pair_left _ _).trans_lt lt
  have hr : u < add t u := (le_pair_right _ _).trans_lt lt
  have ep : add t u - 1 = ⟪t,u⟫*4+(2:V) := by simpa using pred_tag ⟪t,u⟫ 2
  have ed : (add t u - 1)/4 = ⟪t,u⟫ := by rw [ep]; simpa using tag_div ⟪t,u⟫ 2 (by decide)
  have em : (add t u - 1)%4 = (2:V) := by rw [ep]; simpa using tag_mod ⟪t,u⟫ 2 (by decide)
  have hn0 : (2:V) ≠ 0 := by exact_mod_cast (by decide : (2:Nat) ≠ 0)
  have hn1 : (2:V) ≠ 1 := by exact_mod_cast (by decide : (2:Nat) ≠ 1)
  rw [encodeTerm_eq]
  simp [ed, em, ne_of_gt pos, hn0, hn1, prevEncodedTerm _ _ hl, prevEncodedTerm _ _ hr]

@[simp] theorem encode_mul (t u : V) : encodeTerm (mul t u) = qqMul (encodeTerm t) (encodeTerm u) := by
  have pos : 0 < mul t u := by
    apply lt_of_le_of_lt (zero_le ⟪t,u⟫)
    simpa [mul] using tag_lt ⟪t,u⟫ 4 (by decide)
  have lt := tag_lt ⟪t,u⟫ 4 (by decide)
  have hl : t < mul t u := (le_pair_left _ _).trans_lt lt
  have hr : u < mul t u := (le_pair_right _ _).trans_lt lt
  have ep : mul t u - 1 = ⟪t,u⟫*4+(3:V) := by simpa using pred_tag ⟪t,u⟫ 3
  have ed : (mul t u - 1)/4 = ⟪t,u⟫ := by rw [ep]; simpa using tag_div ⟪t,u⟫ 3 (by decide)
  have em : (mul t u - 1)%4 = (3:V) := by rw [ep]; simpa using tag_mod ⟪t,u⟫ 3 (by decide)
  have hn0 : (3:V) ≠ 0 := by exact_mod_cast (by decide : (3:Nat) ≠ 0)
  have hn1 : (3:V) ≠ 1 := by exact_mod_cast (by decide : (3:Nat) ≠ 1)
  rw [encodeTerm_eq]
  simp [ed, em, ne_of_gt pos, hn0, hn1, prevEncodedTerm _ _ hl, prevEncodedTerm _ _ hr]


end
end PropSnd.NumeralRule.NamedEncode
