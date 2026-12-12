module

public import TruthLib.Checker.Replace
public import Foundation.Vorspiel.Computability.Primrec

/-!
# An executable primitive recursive program for the arithmetic replacement graph

The external calculation is on lists of numbers, whereas the object
theory computes with arithmetic sequences. Their lookups agree at *all*
indices, including out-of-range reads, so this is a proof for total
functions, not merely on the subdomain of accepted certificates.
-/
@[expose] public section
namespace TruthLib.Checker.Replace
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Explicit one-step numeric program. Arguments: leaf, replacement
certificate, input number, previous results in increasing index order. -/
def next (g q d : ℕ) (xs : List ℕ) : ℕ :=
  let s := (d-1).unpair.1
  let i := (d-1).unpair.2.unpair.1
  let a := (d-1).unpair.2.unpair.2
  let p := a.unpair.1
  let b := a.unpair.2
  let t := b.unpair.1
  let c := b.unpair.2
  let f := fun j ↦ xs.getD j 0
  let make := fun j r ↦ Nat.pair s (Nat.pair j r) + 1
  if i = 2 then make 2 (Nat.pair p (Nat.pair t (Nat.pair (f c.unpair.1) (f c.unpair.2))))
  else if i = 3 then make 3 (Nat.pair p (Nat.pair t (f c)))
  else if i = 4 then make 4 (Nat.pair p (f b))
  else if i = 5 then make 5 (Nat.pair p (Nat.pair t (f c)))
  else if i = 6 then make 6 (f a)
  else if i = 7 then make 7 (f a)
  else if i = 8 then make 8 (Nat.pair p (Nat.pair (f t) (f c)))
  else if i = 9 then if a = g then make 6 q else d
  else d

def rows (g q : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 =>
    let xs := rows g q d
    xs.concat (next g q d xs)

def translate (g q d : ℕ) : ℕ := next g q d (rows g q d)

private theorem unpair_nat (d : ℕ) : unpair d = Nat.unpair d := by
  have h := Nat.unpair_pair (π₁ d) (π₂ d)
  rw [← nat_pair_eq, pair_unpair] at h
  exact h.symm

private theorem decode_nat (d : ℕ) : (fstIdx d, sndIdx d) = (d-1).unpair := by
  change unpair (Arithmetic.sub d 1) = _
  rw [unpair_nat]
  congr 1
  cases d with
  | zero => exact Arithmetic.zero_sub (V := ℕ) 1
  | succ d => exact Arithmetic.add_sub_self (a := d) (b := 1)

private theorem next_eq (g q d : ℕ) (xs : List ℕ) :
    next g q d xs = step g q d (fun j ↦ xs.getD j 0) := by
  have h1 : fstIdx d = (d-1).unpair.1 := congrArg Prod.fst (decode_nat d)
  have h2 : sndIdx d = (d-1).unpair.2 := congrArg Prod.snd (decode_nat d)
  simp only [step, pick, next, h1, h2, pi₁, pi₂, unpair_nat, andIntro, orIntro,
    allIntro, exsIntro, wkRule, shiftRule, cutRule, nat_pair_eq]
  congr!

private theorem read_eq (g q d : ℕ) :
    (fun j ↦ ((List.range d).map (run g q)).getD j 0) = znth (table g q d) := by
  funext i
  by_cases hi : i < d
  · simp [List.getD, hi, table_read _ _ _ _ hi]
  · have h := not_lt.mp hi
    have hz : znth (table g q d) i = 0 :=
      znth_prop_not (.inr (by rw [(table_spec g q d).2.1]; exact le_iff_lt_succ.mpr (Nat.lt_succ_of_le h)))
    simp [List.getD, hi, hz]

private theorem next_all (g q d : ℕ) :
    next g q d ((List.range d).map (run g q)) = run g q d := by
  rw [next_eq,read_eq]
  rfl

theorem rows_eq (g q d : ℕ) :
    rows g q d = (List.range d).map (run g q) := by
  induction d with
  | zero => simp [rows]
  | succ d ih => simp [rows,ih,next_all,List.concat_eq_append,List.range_succ]

theorem translate_eq (g q d : ℕ) : translate g q d = run g q d := by
  rw [translate,rows_eq,next_all]

set_option maxHeartbeats 1500000 in
private theorem next_primrec :
    Primrec₂ fun (z : ℕ × ℕ) (xs : List ℕ) ↦ some (next z.1 z.2 xs.length xs) := by
  unfold next
  dsimp only
  primrec

/-- Joint, not merely separately in each fixed external parameter. -/
theorem translate_primrec_joint :
    Primrec₂ fun (z : ℕ × ℕ) d ↦ translate z.1 z.2 d := by
  apply Primrec.nat_strong_rec _ next_primrec
  intro z n
  simp only [translate_eq, List.length_map, List.length_range, next_all]

set_option maxHeartbeats 700000 in
theorem translate_primrec (g q : ℕ) : Primrec (translate g q) := by
  have h := translate_primrec_joint.comp (Primrec.const (α := ℕ) (g,q)) Primrec.id
  exact h.of_eq (by intro n; rfl)

theorem run_primrec (g q : ℕ) : Primrec (run g q) :=
  (translate_primrec g q).of_eq (translate_eq g q)

theorem cast_translate {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (g q d : ℕ) :
    (translate g q d : V) = run (g:V) (q:V) (d:V) := by
  rw [translate_eq]
  exact DefinedFunction.shigmaOne_absolute_func V (φ := graph)
    (f := fun v ↦ run (v 0) (v 1) (v 2)) (f' := fun v ↦ run (v 0) (v 1) (v 2))
    run_defined run_defined ![g,q,d]

end TruthLib.Checker.Replace
