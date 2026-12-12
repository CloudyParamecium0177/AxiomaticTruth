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

/-- A substitution under k binders leaves the k inner variables fixed,
with the closed replacement in the last slot. -/
def Window (t k w : M) : Prop :=
  IsUTermVec ℒₒᵣ (k+1) w ∧ (∀ i < k, w.[i] = ^#i) ∧ w.[k] = t

theorem window_single {t : M} (ht : IsSemiterm ℒₒᵣ 0 t) :
    Window t 0 (?[t] : M) := by
  simp [Window,ht.isUTerm]

theorem Window.lift {t k w : M} (h : Window t k w) (ht : IsSemiterm ℒₒᵣ 0 t) :
    Window t (k+1) (qVec ℒₒᵣ w) := by
  refine ⟨h.1.qVec,?_,?_⟩
  · intro i hi
    rcases zero_or_succ i with rfl|⟨j,rfl⟩
    · simp [qVec]
    · have hj : j < k := by simpa using hi
      rw [nth_qVec_succ h.1 (hj.trans (lt_add_one k)),h.2.1 j hj,termBShift_bvar]
  · rw [nth_qVec_succ h.1 (lt_add_one k),h.2.2,termBShift_zero ht]

theorem subst_terms (t : M) (T : GroundTrace.Table M)
    (ok : ∀ k x y, T.seen k x y → TermRow (some t) T k x y) :
    ∀ x k y, T.seen k x y → IsSemiterm ℒₒᵣ (k+1) x ∧
      ∀ w, Window t k w → y = termSubst ℒₒᵣ w x := by
  intro x
  induction x using ISigma1.pi1_order_induction
  · simp only [GroundTrace.Table.seen,pair_eq,Window]
    definability
  case ind x ih =>
    intro k y hy
    rcases ok k x y hy with ⟨i,hi,rfl,rfl⟩ | ⟨h,rfl⟩ | ⟨f,hf,rfl,rfl⟩ |
      ⟨f,a,b,c,d,hf,ha,hb,rfl,rfl⟩
    · rw [bv_eq]
      exact ⟨by simpa using hi.trans (lt_add_one k),
        fun w hw => by rw [termSubst_bvar,hw.2.1 i hi]⟩
    · have he := Option.some.inj h
      rw [bv_eq]
      exact ⟨by simp,fun w hw => by rw [termSubst_bvar,hw.2.2,he]⟩
    · rcases hf with rfl|rfl
      · rw [zero_code]
        exact ⟨zero_semiterm,fun _ _ => (termSubst_zero zero_semiterm).symm⟩
      · rw [one_code]
        exact ⟨one_semiterm,fun _ _ => (termSubst_zero one_semiterm).symm⟩
    · rcases hf with rfl|rfl
      · obtain ⟨ha',hc⟩ := ih a (by rw [add_code]; simp) _ _ ha
        obtain ⟨hb',hd⟩ := ih b (by rw [add_code]; simp) _ _ hb
        rw [add_code,add_code]
        refine ⟨by simp [qqAdd,ha',hb'],?_⟩
        intro w hw
        simp [qqAdd,ha'.isUTerm,hb'.isUTerm,hc w hw,hd w hw]
      · obtain ⟨ha',hc⟩ := ih a (by rw [mul_code]; simp) _ _ ha
        obtain ⟨hb',hd⟩ := ih b (by rw [mul_code]; simp) _ _ hb
        rw [mul_code,mul_code]
        refine ⟨by simp [qqMul,ha',hb'],?_⟩
        intro w hw
        simp [qqMul,ha'.isUTerm,hb'.isUTerm,hc w hw,hd w hw]
end Trace

end TruthLib.RigidityArithmeticUpper.Tower
