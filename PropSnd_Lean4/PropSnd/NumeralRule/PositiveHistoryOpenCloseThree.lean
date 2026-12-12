import PropSnd.NumeralRule.PositiveHistoryOpenExistentialCongruence

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance openCloseDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

private theorem pure_generalize {P : F V 1} (h : 𝓣open ⊢ P.free) :
    𝓣open ⊢ ∀' P := by
  classical
  have h' : (([] : List (F V 0)).map fun f => f.shift) ⊢[𝓣open] P.free := of'! h
  exact (FiniteContext.provable_iff_provable).mpr (TProof.generalize! h')

/-- Uniform ordinary PA closure over three actually free names. The
argument is an arbitrary internally coded typed formula. -/
theorem native_close_three (A : F V 3) (hA : A.shift=A)
    (h : 𝓣open ⊢ A.subst ![&'0,&'1,&'2]) :
    𝓣open ⊢ ∀' ∀' ∀' A := by
  let x₀ : Bootstrapping.Term V ℒₒᵣ := &'0
  let x₁ : Bootstrapping.Term V ℒₒᵣ := &'1
  let P : F V 1 := A.subst ![#'0,x₀.bShift,x₁.bShift]
  have hP : P.free = A.subst ![&'0,&'1,&'2] := by
    simp [P,x₀,x₁,Bootstrapping.Semiformula.free,
      Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
      hA,one_add_one_eq_two]
  have hp := pure_generalize (hP.symm ▸ h)
  let Q : F V 1 := (∀' A).subst ![#'0,x₀.bShift]
  have hQ : Q.free = ∀' P := by
    simp [Q,P,x₀,x₁,Bootstrapping.Semiformula.free,
      Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
      Bootstrapping.SemitermVec.q,hA]
  have hq := pure_generalize (hQ.symm ▸ hp)
  have hR : (∀' ∀' A).free = ∀' Q := by
    simp [Q,x₀,Bootstrapping.Semiformula.free,Bootstrapping.SemitermVec.q,hA]
  exact pure_generalize (hR.symm ▸ hq)

end
end PropSnd.NumeralRule.PositiveHistory
