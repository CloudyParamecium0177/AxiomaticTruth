import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness
import PropSnd.NumeralRule.PositiveHistoryBoxMajorant
import PropSnd.NumeralRule.PositiveHistoryVectorParity

/-! Search a bounded initial interval of ranks for the first code that
does not fit below the original signed-prefix bound. No rank formulas
are evaluated as truth here. A finite collection of fixed generators
can be supplied via maxOutputsP. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.NumeralRule.CountableWitness
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private eq_nat_of_le from PropSnd.NumeralRule.PositiveHistoryVectorParity

/-- Evaluation of every fixed actual PR program is absolute on numeral
points, using its own Σ₁ graph and uniqueness in the target. -/
theorem program_eval_nat_cast (P : Program) (n : ℕ) :
    P.eval (n : V) = ((P.eval n : ℕ) : V) := by
  let m : ℕ := P.eval n
  have hn : ℕ ⊧/![m,n] P.graph.val :=
    by simp [(Program.impl (V:=ℕ) P).spec.iff, m]
  have hv := sigmaOne_upward_absolute V P.graph ![m,n] hn
  have ha : (fun i : Fin 2 => ((![m,n] i : ℕ) : V)) = ![(m:V),(n:V)] := by
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ => rfl
  rw [ha] at hv
  have hval : (m : V) = P.eval (n : V) := by
    simpa only [(Program.impl (V:=V) P).spec.iff, Matrix.cons_val_zero, Matrix.cons_val_one] using hv
  exact hval.symm

def rankCapStep (P : Program) : Program :=
  .condEq Program.k Program.acc
    (.condEq (.testLt (.call P Program.k) Program.par) .one (.plus Program.acc .one) Program.acc)
    Program.acc

def rankCapScan (P : Program) : Program :=
  Program.recN .zero (rankCapStep P)

def rankCapP (P : Program) : Program := .call (rankCapScan P) (.pair .arg .arg)

theorem rankCapScan_succ (P : Program) (n p : V) :
    (rankCapScan P).eval ⟪n+1,p⟫ =
      if n = (rankCapScan P).eval ⟪n,p⟫ ∧ P.eval n < p then
        (rankCapScan P).eval ⟪n,p⟫ + 1 else (rankCapScan P).eval ⟪n,p⟫ := by
  change (Program.recN .zero (rankCapStep P)).eval ⟪n+1,p⟫ = _
  rw [Program.eval_rec_succ]
  let r := (rankCapScan P).eval ⟪n,p⟫
  change (rankCapStep P).eval ⟪n,⟪r,p⟫⟫ =
    if n = r ∧ P.eval n < p then r+1 else r
  by_cases h₁ : n=r <;> by_cases h₂ : P.eval n<p <;>
    simp [rankCapStep,Program.k,Program.acc,Program.par,h₁,h₂]

theorem rankCapScan_spec (P : Program) (p n : V) :
    let r := (rankCapScan P).eval ⟪n,p⟫
    r ≤ n ∧ (∀ i < r, P.eval i < p) ∧ (r < n → ¬ P.eval r < p) := by
  induction n using paInd
  · arith_def
  case z => simp [rankCapScan]
  case step n ih =>
    let r := (rankCapScan P).eval ⟪n,p⟫
    change r ≤ n ∧ (∀ i < r, P.eval i < p) ∧ (r<n → ¬P.eval r<p) at ih
    let good := fun z : V => z ≤ n+1 ∧ (∀ i < z, P.eval i < p) ∧ (z<n+1 → ¬P.eval z<p)
    change good ((rankCapScan P).eval ⟪n+1,p⟫)
    rw [rankCapScan_succ]
    change good (if n = r ∧ P.eval n < p then r+1 else r)
    by_cases hr : n = r ∧ P.eval n < p
    · rw [if_pos hr, ←hr.1]
      refine ⟨le_rfl,?_,fun h => (_root_.lt_irrefl _ h).elim⟩
      intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
      · exact ih.2.1 _ (hr.1 ▸ h)
      · exact hr.2
    · rw [if_neg hr]
      refine ⟨ih.1.trans (lt_add_one _).le,ih.2.1,?_⟩
      intro _ h
      rcases lt_or_eq_of_le ih.1 with lt | eq
      · exact ih.2.2 lt h
      · exact hr ⟨eq.symm,eq ▸ h⟩

theorem rankCapP_spec (P : Program) (p : V) :
    (rankCapP P).eval p ≤ p ∧ (∀ i < (rankCapP P).eval p, P.eval i < p) ∧
      ((rankCapP P).eval p < p → ¬ P.eval ((rankCapP P).eval p) < p) := by
  simpa [rankCapP] using rankCapScan_spec P p p

theorem rankCapP_nonstandard (P : Program) (p : V) (hp : Nonstandard p) :
    Nonstandard ((rankCapP P).eval p) := by
  intro n
  apply lt_of_not_ge
  intro h
  obtain ⟨i,hi⟩ := eq_nat_of_le n ((rankCapP P).eval p) h
  have lt : (rankCapP P).eval p < p := by rw [hi]; exact hp i
  apply (rankCapP_spec P p).2.2 lt
  rw [hi,program_eval_nat_cast]
  exact hp (P.eval i)

theorem rankCapP_bounds_family (ps : List Program) {P : Program} (mem : P ∈ ps)
    (p i : V) (hi : i < (rankCapP (maxOutputsP ps)).eval p) : P.eval i < p :=
  (maxOutputs_bounds mem i).trans_lt ((rankCapP_spec (maxOutputsP ps) p).2.1 i hi)

theorem rankCapP_primrec (P : Program) : Primrec (Native.run (rankCapP P)) :=
  Native.run_primrec _

#print axioms program_eval_nat_cast
#print axioms rankCapP_spec
#print axioms rankCapP_nonstandard
#print axioms rankCapP_bounds_family
#print axioms rankCapP_primrec

end PropSnd.NumeralRule.PositiveHistory
