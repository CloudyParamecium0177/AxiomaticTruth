
import PropSnd.NumeralRule.PositiveHistoryLocalInduction
import Mathlib.Tactic.FinCases
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
open private eval_lift from PropSnd.Arithmetic.Theory
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def TraceStep (P : V → Prop) (φ : Semisentence L 3) (s x y : V) : Prop :=
  Semiformula.Eval (expanded P) ![s,x,y] Empty.elim φ

def TraceStop (P : V → Prop) (ψ : Semisentence L 2) (s x : V) : Prop :=
  Semiformula.Eval (expanded P) ![s,x] Empty.elim ψ

def TraceWalk (P : V → Prop) (φ : Semisentence L 3) (s k h : V) : Prop :=
  0 < len h ∧ nth h 0 = k ∧
    ∀ i, i+1 < len h → TraceStep P φ s (nth h i) (nth h (i+1))

def TraceStopped (P : V → Prop) (ψ : Semisentence L 2) (s h : V) : Prop :=
  ∃ j, j+1 = len h ∧ TraceStop P ψ s (nth h j)

def traceWalkFormula (φ : Semisentence L 3) : Semisentence L 3 :=
  “h s k. ∃ n, !(lift lenDef) n h ∧ 0 < n ∧ !(lift nthDef) k h 0 ∧
    (∀ i, i+1 < n → ∀ x y, !(lift nthDef) x h i → !(lift nthDef) y h (i+1) → !φ s x y)”

def traceStoppedFormula (ψ : Semisentence L 2) : Semisentence L 2 :=
  “h s. ∃ j n x, !(lift lenDef) n h ∧ j+1 = n ∧ !(lift nthDef) x h j ∧ !ψ s x”

def traceFuelFormula (φ : Semisentence L 3) (ψ : Semisentence L 2) : Semisentence L 3 :=
  “t s k. ∃ h, !(traceWalkFormula φ) h s k ∧
    (!(traceStoppedFormula ψ) h s ∨ !(lift lenDef) (t+1) h)”

theorem traceWalkFormula_read (P : V → Prop) (φ : Semisentence L 3) (s k h : V) :
    Semiformula.Eval (expanded P) ![h,s,k] Empty.elim (traceWalkFormula φ) ↔ TraceWalk P φ s k h := by
  have hv (x : V) : (fun i : Fin 3 =>
      Semiterm.val (expanded P) ![nth h (x+1),nth h x,x,len h,h,s,k] Empty.elim (![#5,#1,#0] i)) =
      ![s,nth h x,nth h (x+1)] := by funext i; fin_cases i <;> rfl
  simp [traceWalkFormula,eval_lift,TraceWalk,TraceStep,hv,eq_comm]

theorem traceStoppedFormula_read (P : V → Prop) (ψ : Semisentence L 2) (s h : V) :
    Semiformula.Eval (expanded P) ![h,s] Empty.elim (traceStoppedFormula ψ) ↔ TraceStopped P ψ s h := by
  have hv (x : V) : (fun i : Fin 2 =>
      Semiterm.val (expanded P) ![nth h x,len h,x,h,s] Empty.elim (![#4,#0] i)) =
      ![s,nth h x] := by funext i; fin_cases i <;> rfl
  simp [traceStoppedFormula,eval_lift,TraceStopped,TraceStop,hv]

theorem traceFuelFormula_read (P : V → Prop) (φ : Semisentence L 3)
    (ψ : Semisentence L 2) (t s k : V) :
    Semiformula.Eval (expanded P) (t :> ![s,k]) Empty.elim (traceFuelFormula φ ψ) ↔
      ∃ h, TraceWalk P φ s k h ∧ (TraceStopped P ψ s h ∨ len h=t+1) := by
  have h1 (x : V) : (fun i : Fin 3 =>
      Semiterm.val (expanded P) ![x,t,s,k] Empty.elim (![#0,#2,#3] i)) = ![x,s,k] := by funext i; fin_cases i <;> rfl
  have h2 (x : V) : (fun i : Fin 2 =>
      Semiterm.val (expanded P) ![x,t,s,k] Empty.elim (![#0,#2] i)) = ![x,s] := by funext i; fin_cases i <;> rfl
  simp [traceFuelFormula,eval_lift,h1,h2,traceWalkFormula_read,traceStoppedFormula_read,eq_comm]

private theorem traceWalk_start (P : V → Prop) (φ : Semisentence L 3) (s k : V) :
    TraceWalk P φ s k (concat 0 k) := by
  have hl : len (concat 0 k) = 1 := by simp
  refine ⟨by rw [hl]; simp, concat_nth_len' _ _ (by simp),?_⟩
  intro i hi
  rw [hl] at hi
  exact False.elim ((not_lt_of_ge (show (1:V) ≤ i+1 from le_add_self)) hi)

private theorem traceWalk_append {P : V → Prop} {φ : Semisentence L 3} {h s k i y : V}
    (wh : TraceWalk P φ s k h) (hi : i+1 = len h)
    (step : TraceStep P φ s (nth h i) y) :
    TraceWalk P φ s k (concat h y) := by
  have hl : len (concat h y) = len h + 1 := by simp
  refine ⟨by rw [hl]; exact pos_iff_one_le.mpr le_add_self,
    (concat_nth_lt _ _ wh.1).trans wh.2.1,?_⟩
  intro j hj
  rw [hl,add_lt_add_iff_right] at hj
  have hjl : j < len h := hj
  rw [concat_nth_lt _ _ hjl]
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp (show j+1 < len h+1 by rw [add_lt_add_iff_right]; exact hj)) with hlt | heq
  · rw [concat_nth_lt _ _ hlt]
    exact wh.2.2 j hlt
  · rw [concat_nth_len' _ _ heq.symm]
    have hji : j=i := add_right_cancel (heq.trans hi.symm)
    subst j
    exact step

/-- The existential induction statement is the actual L formula for
a coded list and its transitions. Stopped lists persist at later fuel
values; otherwise its length increases by exactly one. -/
theorem localTraceFuel {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (d s k : V) (φ : Semisentence L 3) (ψ : Semisentence L 2)
    (advance : ∀ h, TraceWalk (localTruthAt U d) φ s k h →
      ∀ j, j+1=len h → ¬ TraceStop (localTruthAt U d) ψ s (nth h j) →
      ∃ y, TraceStep (localTruthAt U d) φ s (nth h j) y) (fuel : V) :
    ∃ h, TraceWalk (localTruthAt U d) φ s k h ∧
      (TraceStopped (localTruthAt U d) ψ s h ∨ len h = fuel+1) := by
  let P := localTruthAt U d
  let A := traceFuelFormula φ ψ
  have read (i : V) : Semiformula.Eval (expanded P) (i :> ![s,k]) Empty.elim A ↔
      ∃ h, TraceWalk P φ s k h ∧ (TraceStopped P ψ s h ∨ len h=i+1) :=
    traceFuelFormula_read P φ ψ i s k
  apply (read fuel).mp
  apply localTruthAt_fullInduction cl θ d A ![s,k] _ _ fuel
  · apply (read 0).mpr
    exact ⟨concat 0 k,traceWalk_start P φ s k,Or.inr (by simp)⟩
  · intro t ih
    apply (read (t+1)).mpr
    obtain ⟨h,wh,stop|len_h⟩ := (read t).mp ih
    · exact ⟨h,wh,Or.inl stop⟩
    · by_cases hs : TraceStop P ψ s (nth h t)
      · exact ⟨h,wh,Or.inl ⟨t,len_h.symm,hs⟩⟩
      · obtain ⟨y,hy⟩ := advance h wh t len_h.symm hs
        exact ⟨concat h y,traceWalk_append wh len_h.symm hy,Or.inr (by simp [len_h])⟩

private theorem traceWalk_rank (r : V → V) [Language.DefinableFunction₁ ℒₒᵣ r]
    (h : V) (steps : ∀ i, i+1 < len h → r (nth h i) < r (nth h (i+1))) :
    ∀ i < len h, i ≤ r (nth h i) := by
  apply paInd
  · arith_def
  · intro _; exact zero_le _
  · intro i ih hi
    exact succ_le_iff_lt.mpr ((ih ((lt_add_one _).trans hi)).trans_lt (steps i hi))

/-- One coded history reaches a designated stop when all running
states have rank below the input cap and steps strictly raise rank.
The arithmetic bound on the number of steps does not depend on the
size of a terminal successor. -/
theorem localTrace_terminates {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (d s k : V) (φ : Semisentence L 3) (ψ : Semisentence L 2)
    (r : V → V) [Language.DefinableFunction₁ ℒₒᵣ r]
    (advance : ∀ h, TraceWalk (localTruthAt U d) φ s k h →
      ∀ j, j+1=len h → ¬ TraceStop (localTruthAt U d) ψ s (nth h j) →
      ∃ y, TraceStep (localTruthAt U d) φ s (nth h j) y)
    (rise : ∀ x y, TraceStep (localTruthAt U d) φ s x y → r x < r y)
    (nonstopBound : ∀ x, ¬ TraceStop (localTruthAt U d) ψ s x → r x < s) :
    ∃ h, TraceWalk (localTruthAt U d) φ s k h ∧ TraceStopped (localTruthAt U d) ψ s h := by
  obtain ⟨h,hw,hs | hl⟩ := localTraceFuel cl θ d s k φ ψ advance s
  · exact ⟨h,hw,hs⟩
  · by_cases hh : TraceStop (localTruthAt U d) ψ s (nth h s)
    · exact ⟨h,hw,⟨s,hl.symm,hh⟩⟩
    · have bound := traceWalk_rank r h (fun i hi => rise _ _ (hw.2.2 i hi)) s
        (show s < len h by rw [hl]; exact lt_add_one _)
      exact False.elim ((nonstopBound _ hh).not_ge bound)

end PropSnd.NumeralRule.PositiveHistory
