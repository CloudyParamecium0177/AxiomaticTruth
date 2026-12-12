import PropSnd.NumeralRule.PositiveHistoryTransition
import PropSnd.NumeralRule.WitnessVectorBase
import PropSnd.NumeralRule.PositiveHistoryReindexArithmetic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Same actual witness calculation, exposing the outgoing arithmetic
box parameters. This allows an unpadded compiler to bound the decoded
tuples even when their syntax codes exceed the witness itself. -/
theorem historyStep_query_budget {U : V → Prop}
    (A : Semisentence ℒₒᵣ 4) (s c y x m : V)
    (step : TraceStep U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable) s c y)
    (hb : exQ x m ≤ stateB c) (hs : Sent (exQ x m)) (ht : U (exQ x m)) :
    ∃ g a u, u ≤ g ∧ g < stateB y ∧ a < stateB y ∧
      Semiformula.Evalbm V ![stateB c,g,a,s] A ∧ U (replace x (num u) m) := by
  obtain ⟨p,w,k,b,e,K,B,E,j,v,z,g,d,hc,hy,_,_,_,_,_,_,hg,hd,hB⟩ :=
    (historyStep_read U vectorNamedProvability validFormula updateFormula A growthSourceTable s c y).mp step
  rw [hc] at hb ⊢
  rw [hy]
  simp only [stateB,historyState,pi₁_pair,pi₂_pair] at hb ⊢
  have elig := (growthEligible_read U (exQ x m)).mpr
    ⟨⟨hs,(exTagP_exact _).mpr ⟨x,m,rfl⟩⟩,ht⟩
  obtain ⟨u,hu,hv⟩ := (growthCommon_read U b g).mp ((growthLeast_read U b g).mp hg).1 _ hb elig
  have hw := (growthWitness_read U (exQ x m) u).mp hv
  have exactRow := exTagP_parts x m
  have H := nextBound_inequalities b v K z g d
  refine ⟨g,d,u,hu,hB ▸ H.2.2.2.2.1,hB ▸ H.2.2.2.2.2.1,hd,?_⟩
  simpa only [rowInstance,exactRow.1,exactRow.2] using hw

/-- Any actually true literal existential whose code is below the incoming
bound has a numeral witness below the next recorded bound. No condition
on the rank carried by the outgoing table is used. -/
theorem historyStep_bounds_existential {U : V → Prop}
    (A : Semisentence ℒₒᵣ 4) (s c y x m : V)
    (step : TraceStep U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable) s c y)
    (hb : exQ x m ≤ stateB c) (hs : Sent (exQ x m)) (ht : U (exQ x m)) :
    ∃ a < stateB y, U (replace x (num a) m) := by
  obtain ⟨p,w,k,b,e,K,B,E,j,v,z,g,d,hc,hy,_,_,_,_,_,_,hg,_,hB⟩ :=
    (historyStep_read U vectorNamedProvability validFormula updateFormula A growthSourceTable s c y).mp step
  rw [hc] at hb
  rw [hy]
  simp only [stateB,historyState,pi₁_pair,pi₂_pair] at hb ⊢
  have elig := (growthEligible_read U (exQ x m)).mpr
    ⟨⟨hs,(exTagP_exact _).mpr ⟨x,m,rfl⟩⟩,ht⟩
  obtain ⟨a,ha,hv⟩ := (growthCommon_read U b g).mp ((growthLeast_read U b g).mp hg).1 _ hb elig
  have hw := (growthWitness_read U (exQ x m) a).mp hv
  have exactRow := exTagP_parts x m
  have hlt : g < B := hB ▸ (nextBound_inequalities b v K z g d).2.2.2.2.1
  refine ⟨a,ha.trans_lt hlt,?_⟩
  simpa only [rowInstance,exactRow.1,exactRow.2] using hw

theorem historyStep_bound_of_majorant {U : V → Prop}
    (A : Semisentence ℒₒᵣ 4) (s c y q : V)
    (step : TraceStep U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable) s c y)
    (dom : ∀ g a, Semiformula.Evalbm V ![stateB c,g,a,s] A → q ≤ a) :
    q < stateB y := by
  obtain ⟨p,w,k,b,e,K,B,E,j,v,z,g,d,hc,hy,_,_,_,_,_,_,_,ha,hB⟩ :=
    (historyStep_read U vectorNamedProvability validFormula updateFormula A growthSourceTable s c y).mp step
  rw [hc] at dom
  rw [hy]
  simp only [stateB,historyState,pi₁_pair,pi₂_pair] at dom ⊢
  exact (dom g d ha).trans_lt (hB ▸ (nextBound_inequalities b v K z g d).2.2.2.2.2.1)

end PropSnd.NumeralRule.PositiveHistory
