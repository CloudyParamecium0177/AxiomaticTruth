import PropSnd.NumeralRule.PositiveHistoryBadRankCode
import PropSnd.NumeralRule.PositiveHistoryReindexArithmetic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def requestMatrix (G : Program) (K i w m : V) : V := G.eval ⟪K,⟪i,⟪w,m⟫⟫⟫

private def checkLE (p q : Program) : Program := .condEq (.testLt q p) .one .zero .one

@[simp] private theorem checkLE_read (p q : Program) (v : V) :
    (checkLE p q).eval v = 1 ↔ p.eval v ≤ q.eval v := by
  by_cases h : p.eval v ≤ q.eval v
  · simp [checkLE,h,not_lt_of_ge h]
  · simp [checkLE,h,lt_of_not_ge h]

noncomputable def checkedDescentStageP (G : Program) : Program :=
  let K := Program.fst .arg
  let R := Program.fst (.snd .arg)
  let h := Program.fst (.snd (.snd .arg))
  let bits := Program.fst (.snd (.snd (.snd .arg)))
  let n := Program.fst (.snd (.snd (.snd (.snd .arg))))
  let w := Program.fst (.snd (.snd (.snd (.snd (.snd .arg)))))
  let m := Program.snd (.snd (.snd (.snd (.snd (.snd .arg)))))
  let c := Program.entry h (.plus n (.constant 2))
  let B := Program.fst (.snd (.snd (.snd c)))
  let i := Program.minus R n
  let T := Program.call badRankCodeP (.pair K (.pair (.plus i (.constant 3)) (.pair w m)))
  let Q := Program.exQ .one (.call G (.pair K (.pair (.plus i (.constant 2)) (.pair w m))))
  .testAnd (checkLE w B) (.testAnd (checkLE m B) (.testAnd (.call Program.sentenceTest w)
    (.testAnd (.testEq (.entry bits T) .one) (checkLE Q B))))

theorem checkedDescentStageP_read (G : Program) (K R h bits n w m : V) :
    (checkedDescentStageP G).eval ⟪K,⟪R,⟪h,⟪bits,⟪n,⟪w,m⟫⟫⟫⟫⟫⟫ = 1 ↔
      w ≤ stateB (nth h (n+2)) ∧ m ≤ stateB (nth h (n+2)) ∧ Sent w ∧
      nth bits (badRankCode K ((R-n)+3) w m) = 1 ∧
      exQ 1 (requestMatrix G K ((R-n)+2) w m) ≤ stateB (nth h (n+2)) := by
  simp only [checkedDescentStageP,checkLE_read,Program.andPass,Program.eqPass,Program.sentencePass,
    Program.eval_arg,Program.eval_fst,Program.eval_snd,Program.eval_entry,Program.eval_call,
    Program.eval_plus,Program.eval_minus,Program.eval_pair,Program.eval_one,Program.eval_constant,
    pi₁_pair,pi₂_pair,badRankCodeP_exact,stateB,requestMatrix]
  simp [Program.exQ,Program.neg,Program.allQ,Program.tag,Code.exQ,Code.neg,Code.allQ]

theorem checkedDescent_arith (G : Program) (K R h bits : V) :
    Language.DefinablePred ℒₒᵣ (fun n : V => n ≤ R → ∃ w m,
      w ≤ stateB (nth h (n+2)) ∧ m ≤ stateB (nth h (n+2)) ∧ Sent w ∧
      nth bits (badRankCode K ((R-n)+3) w m) = 1 ∧
      exQ 1 (requestMatrix G K ((R-n)+2) w m) ≤ stateB (nth h (n+2))) := by
  have D : Language.DefinablePred ℒₒᵣ (fun n : V => n ≤ R → ∃ w m,
      (checkedDescentStageP G).eval ⟪K,⟪R,⟪h,⟪bits,⟪n,⟪w,m⟫⟫⟫⟫⟫⟫ = 1) := by
    arith_def
  apply D.of_iff
  intro v
  simp only [checkedDescentStageP_read]

end PropSnd.NumeralRule.PositiveHistory
