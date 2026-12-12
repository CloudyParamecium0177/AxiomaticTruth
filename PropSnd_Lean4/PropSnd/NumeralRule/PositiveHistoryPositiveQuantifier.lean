import PropSnd.NumeralRule.PositiveHistoryPositiveGround
import Foundation.Meta.ClProver

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance positiveQuantDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣p" => (𝗣𝗔 : ArithmeticTheory).internalize V

/-- Native graph input order (u,x); swap to (x,u) under the existential
range guard. Both payload and graph are internally coded. -/
theorem positiveNative_range_terminal (G : Bootstrapping.Semiformula V ℒₒᵣ 2)
    (A : Bootstrapping.Semiformula V ℒₒᵣ 1) (hG : G.shift = G) (hA : A.shift = A) :
    𝓣p ⊢
      (∀' ∀' (G ➝ A.subst ![Bootstrapping.Semiterm.bvar 0])) ➝
      ∀' ((∃' (G.subst ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0])) ➝ A) := by
  classical
  let C : Bootstrapping.Formula V ℒₒᵣ :=
    ∀' ∀' (G ➝ A.subst ![Bootstrapping.Semiterm.bvar 0])
  let R : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
    (∃' (G.subst ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0])) ➝ A
  let u : Bootstrapping.Term V ℒₒᵣ := Bootstrapping.Semiterm.fvar 0
  let x : Bootstrapping.Term V ℒₒᵣ := Bootstrapping.Semiterm.fvar 0
  let Au := A.subst ![u]
  let Gx : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
    G.subst ![u.bShift,Bootstrapping.Semiterm.bvar 0]
  have hC : C.shift = C := by
    simp [C,Bootstrapping.Semiformula.shift_substs,hG,hA]
  have fR : R.free = ((∃' Gx) ➝ Au) := by
    simp [R,Au,Gx,u,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
      Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q,hG,hA]
  let H : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
    (G ➝ A.subst ![Bootstrapping.Semiterm.bvar 0]).subst
      ![Bootstrapping.Semiterm.bvar 0,x.bShift]
  have hs₁ : 𝓣p ⊢! C ➝ ∀' H := by
    have h := TProof.specializeWithCtxAux (T:=𝓣p) (C_id C) x
    simpa [C,H,Bootstrapping.SemitermVec.q] using h
  have hs₂ : 𝓣p ⊢! C ➝ Gx.free ➝ Au.shift := by
    have hv := TProof.specializeWithCtxAux (T:=𝓣p) hs₁ u.shift
    simpa [H,Gx,Au,x,u,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
      Bootstrapping.Semiformula.substs_substs,hG,hA] using hv
  have hStep : 𝓣p ⊢ (C ⋏ ∼Au).shift ➝ (∼Gx).free := by
    have hs : 𝓣p ⊢ C ➝ Gx.free ➝ Au.shift := ⟨hs₂⟩
    simp only [Bootstrapping.Semiformula.shift_and,Bootstrapping.Semiformula.shift_neg,hC,
      Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_neg,
      Bootstrapping.Semiformula.substs_neg] at hs ⊢
    cl_prover [hs]
  have hAll : 𝓣p ⊢ (C ⋏ ∼Au) ➝ ∀' (∼Gx) := ⟨TProof.generalizeAux hStep.get⟩
  have hE : 𝓣p ⊢ (C ⋏ ∼Au) ➝ ∼(∃' Gx) := by simpa using hAll
  have hU : 𝓣p ⊢ C.shift ➝ R.free := by
    rw [hC,fR]
    cl_prover [hE]
  exact ⟨TProof.generalizeAux hU.get⟩

end
end PropSnd.NumeralRule.PositiveHistory
