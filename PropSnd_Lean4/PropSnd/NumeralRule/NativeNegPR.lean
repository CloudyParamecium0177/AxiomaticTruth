import PropSnd.Arithmetic.PrimitiveRecursive
import Foundation.FirstOrder.Bootstrapping.Syntax.Formula.Functions

/-! A fixed executable primitive-recursive compiler for native NNF
complement; agreement with the Foundation complement is verified on every
internal well-formed code by PA induction. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def negRow : Program :=
  let data := .minus Program.k .one
  let i := .fst data
  let d := .snd data
  let lookup := fun p => Program.entry Program.acc p
  let tag := fun j p => Program.plus (.pair (.constant j) p) .one
  let check := fun j p q => Program.condEq i (.constant j) p q
  check 0 (tag 1 d)
    (check 1 (tag 0 d)
    (check 2 (tag 3 .zero)
    (check 3 (tag 2 .zero)
    (check 4 (tag 5 (.pair (lookup (.fst d)) (lookup (.snd d))))
    (check 5 (tag 4 (.pair (lookup (.fst d)) (lookup (.snd d))))
    (check 6 (tag 7 (lookup d))
    (check 7 (tag 6 (lookup d)) .zero)))))))

def nativeNegProgram : Program := byCode negRow .arg .zero

def nativeNegCode (p : V) : V := nativeNegProgram.eval p

theorem nativeNegProgram_primrec : Primrec (Native.run nativeNegProgram) := Native.run_primrec _

private theorem prevNeg (n i : V) (h : i<n) :
    nth (tab negRow n (0:V)) i = nativeNegCode i := by
  rw [tab_entry _ _ _ _ h]
  unfold nativeNegCode nativeNegProgram
  rw [eval_below]
  simp

private theorem neg_eq_row (n : V) :
    nativeNegCode n = negRow.eval ⟪n,⟪tab negRow n (0:V),0⟫⟫ := by
  unfold nativeNegCode nativeNegProgram
  rw [eval_below]
  simp

private theorem nativeNeg_rel (k r v : V) :
    nativeNegCode (^rel k r v) = ^nrel k r v := by
  rw [neg_eq_row]
  generalize tab negRow (^rel k r v) (0:V) = H
  simp [negRow,qqRel,qqNRel,Program.k]

private theorem nativeNeg_nrel (k r v : V) :
    nativeNegCode (^nrel k r v) = ^rel k r v := by
  rw [neg_eq_row]
  generalize tab negRow (^nrel k r v) (0:V) = H
  simp [negRow,qqRel,qqNRel,Program.k]

private theorem nativeNeg_verum : nativeNegCode (^⊤ : V) = ^⊥ := by
  rw [neg_eq_row]
  generalize tab negRow (^⊤ : V) 0 = H
  simp [negRow,qqVerum,qqFalsum,Program.k]

private theorem nativeNeg_falsum : nativeNegCode (^⊥ : V) = ^⊤ := by
  rw [neg_eq_row]
  generalize tab negRow (^⊥ : V) 0 = H
  simp [negRow,qqVerum,qqFalsum,Program.k]

private theorem nativeNeg_and (p q : V) :
    nativeNegCode (p ^⋏ q) = nativeNegCode p ^⋎ nativeNegCode q := by
  have hp := prevNeg _ p (lt_K!_left p q)
  have hq := prevNeg _ q (lt_K!_right p q)
  rw [neg_eq_row]
  generalize tab negRow (p ^⋏ q) 0 = H at hp hq ⊢
  simp [negRow,qqAnd,qqOr,Program.k,Program.acc,hp,hq]

private theorem nativeNeg_or (p q : V) :
    nativeNegCode (p ^⋎ q) = nativeNegCode p ^⋏ nativeNegCode q := by
  have hp := prevNeg _ p (lt_or_left p q)
  have hq := prevNeg _ q (lt_or_right p q)
  rw [neg_eq_row]
  generalize tab negRow (p ^⋎ q) 0 = H at hp hq ⊢
  simp [negRow,qqAnd,qqOr,Program.k,Program.acc,hp,hq]

private theorem nativeNeg_all (p : V) :
    nativeNegCode (^∀ p) = ^∃ (nativeNegCode p) := by
  have hp := prevNeg _ p (lt_forall p)
  rw [neg_eq_row]
  generalize tab negRow (^∀ p) 0 = H at hp ⊢
  simp [negRow,qqAll,qqEx,Program.k,Program.acc,hp]

private theorem nativeNeg_ex (p : V) :
    nativeNegCode (^∃ p) = ^∀ (nativeNegCode p) := by
  have hp := prevNeg _ p (lt_exists p)
  rw [neg_eq_row]
  generalize tab negRow (^∃ p) 0 = H at hp ⊢
  simp [negRow,qqAll,qqEx,Program.k,Program.acc,hp]

theorem nativeNegCode_exact {p : V} (hp : IsUFormula ℒₒᵣ p) :
    nativeNegCode p = neg ℒₒᵣ p := by
  suffices h : ∀ b : V, ∀ p < b, IsUFormula ℒₒᵣ p → nativeNegCode p = neg ℒₒᵣ p from
    h (p+1) p (lt_add_one p) hp
  apply paInd
  · unfold nativeNegCode
    arith_def
  · intro p h; exact (not_lt_of_ge (zero_le p) h).elim
  · intro b ih p hpLt h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hpLt) with hh | he
    · exact ih _ hh h
    subst p
    rcases h.case with (⟨k,r,v,hR,hv,rfl⟩ | ⟨k,r,v,hR,hv,rfl⟩ | rfl | rfl |
      ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · rw [nativeNeg_rel,neg_rel hR hv]
    · rw [nativeNeg_nrel,neg_nrel hR hv]
    · rw [nativeNeg_verum,neg_verum (L:=ℒₒᵣ)]
    · rw [nativeNeg_falsum,neg_falsum (L:=ℒₒᵣ)]
    · rw [nativeNeg_and,neg_and hp hq,ih p (lt_K!_left p q) hp,ih q (lt_K!_right p q) hq]
    · rw [nativeNeg_or,neg_or hp hq,ih p (lt_or_left p q) hp,ih q (lt_or_right p q) hq]
    · rw [nativeNeg_all,neg_all hp,ih p (lt_forall p) hp]
    · rw [nativeNeg_ex,neg_ex hp,ih p (lt_exists p) hp]

end
end PropSnd.NumeralRule.FinitePAProof
