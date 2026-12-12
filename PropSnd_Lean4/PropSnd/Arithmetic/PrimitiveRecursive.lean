import PropSnd.Arithmetic.Executable
import Mathlib.Computability.Primrec

/-! Primitive recursiveness of the existing program language, including its internal
sequence operations. The proof connects the executable interpreter to Mathlib's
inductive definition, independently of arithmetic representability. -/
namespace PropSnd.Arithmetic.Native

private theorem encode_prim : Primrec encode := by
  apply Primrec.encode.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [encode, Encodable.encode_list_cons, ih]

private theorem decode_prim : Primrec decode := by
  apply (Primrec.ofNat (List Nat)).of_eq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [decode]
    | succ n =>
      rw [decode, Denumerable.list_ofNat_succ, ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le n))]
      rfl

open private insertBit from PropSnd.Arithmetic.Executable

private theorem insertBit_prim : Primrec₂ insertBit := by
  have hp : Primrec fun v : Nat × Nat => 2 ^ v.1 :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) Primrec.fst
  change Primrec fun v : Nat × Nat => if (v.2 / 2 ^ v.1) % 2 = 1 then v.2 else v.2 + 2 ^ v.1
  exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.snd hp) (Primrec.const 2)) (Primrec.const 1))
    Primrec.snd (Primrec.nat_add.comp Primrec.snd hp)

/-- Every fixed program denotes a primitive recursive numerical function. -/
theorem run_primrec (p : Program) : Primrec (run p) := by
  induction p with
  | arg => exact Primrec.id
  | zero => exact Primrec.const 0
  | one => exact Primrec.const 1
  | plus _ _ h k => exact Primrec.nat_add.comp h k
  | times _ _ h k => exact Primrec.nat_mul.comp h k
  | minus _ _ h k => exact Primrec.nat_sub.comp h k
  | quot _ _ h k => exact Primrec.nat_div.comp h k
  | modulo _ _ h k => exact Primrec.nat_mod.comp h k
  | ins _ _ h k => exact insertBit_prim.comp h k
  | pair _ _ h k => exact Primrec₂.natPair.comp h k
  | fst _ h => exact Primrec.fst.comp (Primrec.unpair.comp h)
  | snd _ h => exact Primrec.snd.comp (Primrec.unpair.comp h)
  | length _ h => exact Primrec.list_length.comp (decode_prim.comp h)
  | entry _ _ h k => exact Primrec.option_getD.comp (Primrec.list_getElem?.comp (decode_prim.comp h) k) (Primrec.const 0)
  | snoc _ _ h k => exact encode_prim.comp (Primrec.list_append.comp (decode_prim.comp h) (Primrec.list_cons.comp k (Primrec.const [])))
  | condEq _ _ _ _ h k ha hb => exact Primrec.ite (Primrec.eq.comp h k) ha hb
  | call _ _ h k => exact h.comp k
  | recN b s hb hs =>
    let count : Nat → Nat := fun x => x.unpair.1
    let param : Nat → Nat := fun x => x.unpair.2
    have hc : Primrec count := Primrec.fst.comp Primrec.unpair
    have ht : Primrec param := Primrec.snd.comp Primrec.unpair
    apply Primrec.nat_rec' (h := fun x z => run s (Nat.pair z.1 (Nat.pair z.2 (param x)))) hc (hb.comp ht)
    exact (hs.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.snd) (ht.comp Primrec.fst)))).to₂

end PropSnd.Arithmetic.Native
