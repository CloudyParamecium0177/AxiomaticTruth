import PropSnd.NumeralRule.WitnessTable
import PropSnd.NumeralRule.WitnessTupleFresh

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open scoped Classical
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000

private def rosterStepP : Program :=
  .condEq (.call Program.sentenceTest Program.k) .one
    (.condEq (.call (signBit (.fst .arg) (.snd .arg)) (.pair Program.par Program.k)) .one
      (.condEq (.call (exTagP .arg) Program.k) .one
        (.snoc Program.acc Program.k) Program.acc) Program.acc)
    Program.acc

noncomputable def existentialRoster (z n : V) : V :=
  (Program.recN .zero rosterStepP).eval ⟪n,z⟫

@[simp] theorem roster_zero (z : V) : existentialRoster z 0 = 0 := by
  simp [existentialRoster]

theorem roster_succ (z n : V) :
    existentialRoster z (n+1) =
      let r := existentialRoster z n
      if Sent n then
        if (signBit (.fst .arg) (.snd .arg)).eval ⟪z,n⟫ = 1 then
          if (exTagP .arg).eval n = 1 then concat r n else r
        else r
      else r := by
  classical
  rw [existentialRoster,Program.eval_rec_succ]
  simp [rosterStepP,existentialRoster,Program.k,Program.par,Program.acc]

noncomputable def rowInstance (p a : V) : V :=
  Code.replace ((exNameP .arg).eval p) (Code.num a) ((exMatrixP .arg).eval p)

/-- Internal exact correspondence with the actual compiler. -/
theorem roster_exact (k z w : V) : ∀ n,
    let r := existentialRoster z n
    let s := scanSteps k ⟪z,w⟫ n
    len r = π₂ (π₂ s) ∧
    len r = len (π₁ (π₂ s)) ∧
    ∀ i < len r,
      Sent (nth r i) ∧ (exTagP .arg).eval (nth r i) = 1 ∧ nth r i < n ∧
      (∃ j < len (π₁ s), nth (π₁ s) j = nth r i) ∧
      nth (π₁ (π₂ s)) i = rowInstance (nth r i) (nth w i) := by
  classical
  apply paInd
  · unfold existentialRoster scanSteps rowInstance
    arith_def
  · simp
  · intro n ih
    rw [roster_succ,scanSteps_recurrence]
    dsimp only
    simp only [pi₁_pair,pi₂_pair]
    split
    · rename_i hSent
      split
      · rename_i hbit
        split
        · rename_i hEx
          simp only [pi₁_pair,pi₂_pair]
          let R := existentialRoster z n
          let S := scanSteps k ⟪z,w⟫ n
          change len (concat R n) = π₂ (π₂ S)+1 ∧
            len (concat R n) = len (concat (π₁ (π₂ S)) (rowInstance n (nth w (π₂ (π₂ S))))) ∧ _
          refine ⟨by rw [len_concat]; exact congrArg (· + 1) ih.1,by rw [len_concat,len_concat]; exact congrArg (· + 1) ih.2.1,?_⟩
          intro i hi
          simp only [len_concat] at hi
          rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | hEq
          · have h := ih.2.2 i hi
            rw [concat_nth_lt _ _ hi,concat_nth_lt _ _ (ih.2.1 ▸ hi)]
            obtain ⟨a,ha,hlt,⟨j,hj,hj'⟩,hw⟩ := h
            exact ⟨a,ha,hlt.trans (lt_add_one _),⟨j,by simpa using hj.trans (lt_add_one _),
              by rw [concat_nth_lt _ _ hj,hj']⟩,hw⟩
          · subst i
            have hNew : nth (concat (π₁ (π₂ S)) (rowInstance n (nth w (π₂ (π₂ S))))) (len R) =
                rowInstance n (nth w (len R)) := by
              rw [ih.2.1,concat_nth_len,←ih.1,ih.2.1]
            rw [concat_nth_len]
            exact ⟨hSent,hEx,lt_add_one _,⟨len (π₁ S),by rw [len_concat]; exact lt_add_one _,concat_nth_len _ _⟩,hNew⟩
        · simp only [pi₁_pair,pi₂_pair]
          refine ⟨ih.1,ih.2.1,?_⟩
          intro i hi
          obtain ⟨hs,he,hl,⟨j,hj,hj'⟩,hw⟩ := ih.2.2 i hi
          exact ⟨hs,he,hl.trans (lt_add_one _),⟨j,by simpa using hj.trans (lt_add_one _),
            by rw [concat_nth_lt _ _ hj,hj']⟩,hw⟩
      · simp only [pi₁_pair,pi₂_pair]
        refine ⟨ih.1,ih.2.1,?_⟩
        intro i hi
        obtain ⟨hs,he,hl,⟨j,hj,hj'⟩,hw⟩ := ih.2.2 i hi
        exact ⟨hs,he,hl.trans (lt_add_one _),⟨j,by simpa using hj.trans (lt_add_one _),
          by rw [concat_nth_lt _ _ hj,hj']⟩,hw⟩
    · refine ⟨ih.1,ih.2.1,?_⟩
      intro i hi
      obtain ⟨hs,he,hl,hj,hw⟩ := ih.2.2 i hi
      exact ⟨hs,he,hl.trans (lt_add_one _),hj,hw⟩

end PropSnd.NumeralRule.WitnessTable
