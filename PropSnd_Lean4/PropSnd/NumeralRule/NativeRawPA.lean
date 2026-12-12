import PropSnd.NumeralRule.NativePureRepresentation

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open ATPortableBounded.GroundTrace
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V]
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000


variable [NatCast V]

theorem raw_minus (h : RawPA V) : V ⊧ₘ* 𝗣𝗔⁻ := by
  refine ⟨?_⟩
  intro σ hs
  cases hs with
  | equal _ he =>
    have heq : V ⊧ₘ* (𝗘𝗤 : ArithmeticTheory) := inferInstance
    exact modelsTheory_iff.mp heq he
  | addZero => simpa [models_iff] using h.addZero
  | addAssoc => simpa [models_iff] using h.addAssoc
  | addComm => simpa [models_iff] using h.addComm
  | addEqOfLt => simpa [models_iff] using h.addEqOfLt
  | zeroLe =>
    have H (x : V) : (0:V) ≤ x := by
      rcases h.ltTri 0 x with hl | he | hg
      · exact .inr hl
      · exact .inl he
      · exact (h.zeroLe x hg).elim
    simpa [models_iff,Structure.le_iff_of_eq_of_lt] using H
  | zeroLtOne => simpa [models_iff] using h.zeroLtOne
  | oneLeOfZeroLt =>
    have H (x : V) (hx : 0 < x) : (1:V) ≤ x := by
      rcases h.ltTri 1 x with hl | he | hg
      · exact .inr hl
      · exact .inl he
      · exact (h.oneLeOfZeroLt x hx hg).elim
    simpa [models_iff,Structure.le_iff_of_eq_of_lt] using H
  | addLtAdd => simpa [models_iff] using h.addLtAdd
  | mulZero => simpa [models_iff] using h.mulZero
  | mulOne => simpa [models_iff] using h.mulOne
  | mulAssoc => simpa [models_iff] using h.mulAssoc
  | mulComm => simpa [models_iff] using h.mulComm
  | mulLtMul => simpa [models_iff] using h.mulLtMul
  | distr => simpa [models_iff] using h.distr
  | ltIrrefl => simpa [models_iff] using h.ltIrrefl
  | ltTrans => simpa [models_iff] using h.ltTrans
  | ltTri => simpa [models_iff] using h.ltTri

theorem raw_induction (h : RawPA V) (p : Semiformula ℒₒᵣ ℕ 1) :
    V ⊧ₘ (succInd p).univCl := by
  suffices ∀ f : ℕ → V, Semiformula.Evalm V ![0] f p →
    (∀ x, Semiformula.Evalm V ![x] f p → Semiformula.Evalm V ![x+1] f p) →
      ∀ x, Semiformula.Evalm V ![x] f p by
    simpa [Semiformula.eval_univCl,succInd,models_iff,Matrix.constant_eq_singleton,Semiformula.eval_substs]
  obtain ⟨q,hq⟩ := pure_formula V p
  intro f
  simpa only [hq,Matrix.constant_eq_singleton] using h.induction q f

theorem raw_peano (h : RawPA V) : V ⊧ₘ* 𝗣𝗔 := by
  simp only [Peano,InductionScheme,ModelsTheory.add_iff,raw_minus h,
    Semantics.ModelsSet.setOf_iff,forall_exists_index,and_imp,true_and]
  rintro _ φ _ rfl
  exact raw_induction h φ

end
end PropSnd.NumeralRule.NativeTrace
