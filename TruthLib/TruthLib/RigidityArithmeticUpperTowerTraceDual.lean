import TruthLib.RigidityArithmeticUpperTowerTraceValue

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

namespace Trace
open ATPortableBounded
open ATPortableBounded.GroundTrace (bv bin atom prop ValueRow TermRow FormulaRow Computes)
set_option maxHeartbeats 1350000
set_option maxRecDepth 2600
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The neutral dual table does not change terms and excludes all
free names, even when the internal binder depth is nonstandard. -/
theorem dual_terms (T : GroundTrace.Table M)
    (ok : ∀ k x y, T.seen k x y → TermRow none T k x y) :
    ∀ x k y, T.seen k x y → (ℒₒᵣ).IsClosedSemiterm k x ∧ y = x := by
  intro x
  induction x using ISigma1.pi1_order_induction
  · simp only [GroundTrace.Table.seen,pair_eq,Language.IsClosedSemiterm]
    definability
  case ind x ih =>
    intro k y hy
    rcases ok k x y hy with ⟨i,hi,rfl,rfl⟩ | ⟨h,_⟩ | ⟨f,hf,rfl,rfl⟩ |
      ⟨f,t,u,a,b,hf,ht,hu,rfl,rfl⟩
    · rw [bv_eq]
      exact ⟨Language.IsClosedSemiterm.bvar_iff.mpr hi,rfl⟩
    · cases h
    · rcases hf with rfl|rfl
      · rw [zero_code]; exact ⟨closed_zero k,rfl⟩
      · rw [one_code]; exact ⟨closed_one k,rfl⟩
    · rcases hf with rfl|rfl
      · obtain ⟨ht',rfl⟩ := ih t (by rw [add_code]; simp) _ _ ht
        obtain ⟨hu',rfl⟩ := ih u (by rw [add_code]; simp) _ _ hu
        rw [add_code]
        exact ⟨closed_add ht' hu',rfl⟩
      · obtain ⟨ht',rfl⟩ := ih t (by rw [mul_code]; simp) _ _ ht
        obtain ⟨hu',rfl⟩ := ih u (by rw [mul_code]; simp) _ _ hu
        rw [mul_code]
        exact ⟨closed_mul ht' hu',rfl⟩

theorem closed_rel {k j x y : M} (hj : (ℒₒᵣ).IsRel (2 : M) j)
    (hx : (ℒₒᵣ).IsClosedSemiterm k x) (hy : (ℒₒᵣ).IsClosedSemiterm k y) :
    (ℒₒᵣ).IsSemisentence k (^rel 2 j ?[x,y]) := by
  apply Language.IsSemisentence.of_shift_eq
  · exact IsSemiformula.rel.mpr ⟨hj,by simp [hx.isSemiterm,hy.isSemiterm]⟩
  · simp [hj,hx.isSemiterm.isUTerm,hy.isSemiterm.isUTerm,hx.termShift_eq,hy.termShift_eq]

theorem closed_nrel {k j x y : M} (hj : (ℒₒᵣ).IsRel (2 : M) j)
    (hx : (ℒₒᵣ).IsClosedSemiterm k x) (hy : (ℒₒᵣ).IsClosedSemiterm k y) :
    (ℒₒᵣ).IsSemisentence k (^nrel 2 j ?[x,y]) := by
  apply Language.IsSemisentence.of_shift_eq
  · exact IsSemiformula.nrel.mpr ⟨hj,by simp [hx.isSemiterm,hy.isSemiterm]⟩
  · simp [hj,hx.isSemiterm.isUTerm,hy.isSemiterm.isUTerm,hx.termShift_eq,hy.termShift_eq]

theorem dual_formulas (T F : GroundTrace.Table M)
    (ht : ∀ k x y, T.seen k x y → TermRow none T k x y)
    (hf : ∀ k x y, F.seen k x y → FormulaRow none T F k x y) :
    ∀ x k y, F.seen k x y → (ℒₒᵣ).IsSemisentence k x ∧ y = neg ℒₒᵣ x := by
  intro x
  induction x using ISigma1.pi1_order_induction
  · simp only [GroundTrace.Table.seen,pair_eq]
    definability
  case ind x ih =>
    intro k y hy
    rcases hf k x y hy with ⟨s,u,j,a,b,c,d,hs,hj,ha,hb,rfl,rfl⟩ |
      ⟨s,u,hs,rfl,rfl⟩ | ⟨s,u,a,b,c,d,hs,ha,hb,rfl,rfl⟩ | ⟨s,u,a,c,hs,ha,rfl,rfl⟩
    · obtain ⟨ha',rfl⟩ := dual_terms T ht _ _ _ ha
      obtain ⟨hb',rfl⟩ := dual_terms T ht _ _ _ hb
      have hvec : IsUTermVec ℒₒᵣ 2 (?[c,d]:M) := by
        simp [ha'.isSemiterm.isUTerm,hb'.isSemiterm.isUTerm]
      rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [rel_code,nrel_code,neg_rel (rel_bit hj) hvec]
        exact ⟨closed_rel (rel_bit hj) ha' hb',rfl⟩
      · rw [nrel_code,rel_code,neg_nrel (rel_bit hj) hvec]
        exact ⟨closed_nrel (rel_bit hj) ha' hb',rfl⟩
    · rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [top_code,bot_code]
    · rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · obtain ⟨ha',rfl⟩ := ih a (by rw [and_code]; simp) _ _ ha
        obtain ⟨hb',rfl⟩ := ih b (by rw [and_code]; simp) _ _ hb
        rw [and_code,or_code,neg_and ha'.isSemiformula.isUFormula hb'.isSemiformula.isUFormula]
        exact ⟨Language.IsSemisentence.and_iff.mpr ⟨ha',hb'⟩,rfl⟩
      · obtain ⟨ha',rfl⟩ := ih a (by rw [or_code]; simp) _ _ ha
        obtain ⟨hb',rfl⟩ := ih b (by rw [or_code]; simp) _ _ hb
        rw [or_code,and_code,neg_or ha'.isSemiformula.isUFormula hb'.isSemiformula.isUFormula]
        exact ⟨Language.IsSemisentence.or_iff.mpr ⟨ha',hb'⟩,rfl⟩
    · rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · obtain ⟨ha',rfl⟩ := ih a (by rw [all_code]; simp) _ _ ha
        rw [all_code,ex_code,neg_all ha'.isSemiformula.isUFormula]
        exact ⟨Language.IsSemisentence.all_iff.mpr ha',rfl⟩
      · obtain ⟨ha',rfl⟩ := ih a (by rw [ex_code]; simp) _ _ ha
        rw [ex_code,all_code,neg_ex ha'.isSemiformula.isUFormula]
        exact ⟨Language.IsSemisentence.exs_iff.mpr ha',rfl⟩

theorem dual {k p q : M} (h : Computes none k p q) :
    (ℒₒᵣ).IsSemisentence k p ∧ q = neg ℒₒᵣ p := by
  obtain ⟨T,F,hp,ht,hf⟩ := h
  exact dual_formulas T F ht hf _ _ _ hp
end Trace

end TruthLib.RigidityArithmeticUpper.Tower
