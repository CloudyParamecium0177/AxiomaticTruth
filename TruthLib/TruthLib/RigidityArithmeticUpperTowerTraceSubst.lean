import TruthLib.RigidityArithmeticUpperTowerTraceWindow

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

theorem subst_formulas {t : M} (ht : IsSemiterm ℒₒᵣ 0 t) (T F : GroundTrace.Table M)
    (ot : ∀ k x y, T.seen k x y → TermRow (some t) T k x y)
    (ofm : ∀ k x y, F.seen k x y → FormulaRow (some t) T F k x y) :
    ∀ x k y, F.seen k x y → IsSemiformula ℒₒᵣ (k+1) x ∧
      ∀ w, Window t k w → y = subst ℒₒᵣ w x := by
  intro x
  induction x using ISigma1.pi1_order_induction
  · simp only [GroundTrace.Table.seen,pair_eq,Window]
    definability
  case ind x ih =>
    intro k y hy
    rcases ofm k x y hy with ⟨s,u,j,a,b,c,d,hs,hj,ha,hb,rfl,rfl⟩ |
      ⟨s,u,hs,rfl,rfl⟩ | ⟨s,u,a,b,c,d,hs,ha,hb,rfl,rfl⟩ | ⟨s,u,a,c,hs,ha,rfl,rfl⟩
    · obtain ⟨ha',hc⟩ := subst_terms t T ot _ _ _ ha
      obtain ⟨hb',hd⟩ := subst_terms t T ot _ _ _ hb
      have hvec : IsSemitermVec ℒₒᵣ 2 (k+1) (?[a,b]:M) := by simp [ha',hb']
      obtain ⟨hs,rfl⟩ := hs
      rcases hs with rfl|rfl
      · rw [rel_code,rel_code]
        refine ⟨IsSemiformula.rel.mpr ⟨rel_bit hj,hvec⟩,?_⟩
        intro w hw
        rw [substs_rel (rel_bit hj) hvec.isUTerm,termSubstVec_cons₂ ha'.isUTerm hb'.isUTerm,
          hc w hw,hd w hw]
      · rw [nrel_code,nrel_code]
        refine ⟨IsSemiformula.nrel.mpr ⟨rel_bit hj,hvec⟩,?_⟩
        intro w hw
        rw [substs_nrel (rel_bit hj) hvec.isUTerm,termSubstVec_cons₂ ha'.isUTerm hb'.isUTerm,
          hc w hw,hd w hw]
    · obtain ⟨hs,rfl⟩ := hs
      rcases hs with rfl|rfl <;> simp [top_code,bot_code]
    · obtain ⟨hs,rfl⟩ := hs
      rcases hs with rfl|rfl
      · obtain ⟨ha',hc⟩ := ih a (by rw [and_code]; simp) _ _ ha
        obtain ⟨hb',hd⟩ := ih b (by rw [and_code]; simp) _ _ hb
        rw [and_code,and_code]
        refine ⟨IsSemiformula.and.mpr ⟨ha',hb'⟩,?_⟩
        intro w hw
        rw [substs_and ha'.isUFormula hb'.isUFormula,hc w hw,hd w hw]
      · obtain ⟨ha',hc⟩ := ih a (by rw [or_code]; simp) _ _ ha
        obtain ⟨hb',hd⟩ := ih b (by rw [or_code]; simp) _ _ hb
        rw [or_code,or_code]
        refine ⟨IsSemiformula.or.mpr ⟨ha',hb'⟩,?_⟩
        intro w hw
        rw [substs_or ha'.isUFormula hb'.isUFormula,hc w hw,hd w hw]
    · obtain ⟨hs,rfl⟩ := hs
      rcases hs with rfl|rfl
      · obtain ⟨ha',hc⟩ := ih a (by rw [all_code]; simp) _ _ ha
        rw [all_code,all_code]
        refine ⟨IsSemiformula.all.mpr ha',?_⟩
        intro w hw
        rw [substs_all ha'.isUFormula,hc _ (hw.lift ht)]
      · obtain ⟨ha',hc⟩ := ih a (by rw [ex_code]; simp) _ _ ha
        rw [ex_code,ex_code]
        refine ⟨IsSemiformula.exs.mpr ha',?_⟩
        intro w hw
        rw [substs_ex ha'.isUFormula,hc _ (hw.lift ht)]

theorem subst_one {t p q : M} (ht : IsSemiterm ℒₒᵣ 0 t) (h : Computes (some t) 0 p q) :
    q = substs1 ℒₒᵣ t p := by
  obtain ⟨T,F,hp,ot,ofm⟩ := h
  exact (subst_formulas ht T F ot ofm _ _ _ hp).2 _ (window_single ht)
end Trace

end TruthLib.RigidityArithmeticUpper.Tower
