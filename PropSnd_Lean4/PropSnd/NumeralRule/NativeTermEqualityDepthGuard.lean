import PropSnd.NumeralRule.NativeEqualityTransportCoordinates
import PropSnd.NumeralRule.NativeTermEqualityLeafPR

/-! In the actual binder-depth coordinate vectors the older bound names
match literally. The only potentially distinct final slot is exactly the
equality asserted by the shifted guard. -/
namespace PropSnd.NumeralRule.NativeEqualityTransportCoordinates
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem depthVec_before_last {t u : V} (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u) (d : V) :
    ∀ i < d, (depthVec t d).[i] = (depthVec u d).[i] := by
  induction d using paInd
  · unfold depthVec; arith_def
  case z => intro i hi; exact (not_lt_of_ge (zero_le i) hi).elim
  case step d ih =>
    intro i hi
    rw [depthVec_step (depthVec_legal ht d),depthVec_step (depthVec_legal hu d)]
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp
    · have hj : j<d := by simpa using hi
      rw [nth_adjoin_succ,nth_adjoin_succ,
        nth_termShiftVec (depthVec_legal ht d).isUTerm (hj.trans (lt_add_one _)),
        nth_termShiftVec (depthVec_legal hu d).isUTerm (hj.trans (lt_add_one _)),ih j hj]

theorem depthVec_last_step {t : V} (ht : IsTerm ℒₒᵣ t) (d : V) :
    (depthVec t (d+1)).[d+1] = termShift ℒₒᵣ ((depthVec t d).[d]) := by
  rw [depthVec_step (depthVec_legal ht d),nth_adjoin_succ,
    nth_termShiftVec (depthVec_legal ht d).isUTerm (lt_add_one _)]

theorem depthGuard_last {t u : V} (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u) (d : V) :
    depthFormula (neg ℒₒᵣ (qqEQ t u)) d =
      neg ℒₒᵣ (qqEQ (depthVec t d).[d] (depthVec u d).[d]) := by
  induction d using paInd
  · letI : Language.DefinableFunction₁ ℒₒᵣ (neg ℒₒᵣ : V → V) := fromSigma
    letI : Language.DefinableFunction₂ ℒₒᵣ (qqEQ : V → V → V) := by unfold qqEQ; arith_def
    unfold depthVec depthFormula
    arith_def
  case z => simp [depthFormula_zero,depthVec_zero]
  case step d ih =>
    let x : Bootstrapping.Term V ℒₒᵣ := ⟨(depthVec t d).[d],(depthVec_legal ht d).nth (lt_add_one _)⟩
    let y : Bootstrapping.Term V ℒₒᵣ := ⟨(depthVec u d).[d],(depthVec_legal hu d).nth (lt_add_one _)⟩
    have E : IsFormula ℒₒᵣ (qqEQ (depthVec t d).[d] (depthVec u d).[d]) := (x ≐ y).isSemiformula_zero
    have H : IsUFormula ℒₒᵣ (depthFormula (neg ℒₒᵣ (qqEQ t u)) d) := by rw [ih]; exact E.neg.isUFormula
    rw [depthFormula_step H,ih,shift_neg E,depthVec_last_step ht,depthVec_last_step hu]
    have E' : (x ≐ y).shift = (x.shift ≐ y.shift) := by simp
    exact congrArg (fun F : Bootstrapping.Formula V ℒₒᵣ => neg ℒₒᵣ F.val) E'

theorem depthGuard_checked {t u : V} (ht : IsTerm ℒₒᵣ t) (hu : IsTerm ℒₒᵣ u) (d : V) :
    ∀ i<d+1, (depthVec t d).[i] = (depthVec u d).[i] ∨
      depthFormula (neg ℒₒᵣ (qqEQ t u)) d =
        neg ℒₒᵣ (qqEQ (depthVec t d).[i] (depthVec u d).[i]) := by
  intro i hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with he | rfl
  · exact .inl (depthVec_before_last ht hu d i he)
  · exact .inr (depthGuard_last ht hu _)

end
end PropSnd.NumeralRule.NativeEqualityTransportCoordinates
