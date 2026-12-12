import PropSnd.NumeralRule.PositiveHistoryOpenExistentialCongruence

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d3CtxDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

open private ctxExIntro from PropSnd.NumeralRule.WitnessTupleTypedPrepend in
theorem native_ctx_all_elim {Γ : List (F V 0)} {M : F V 1} (t : Bootstrapping.Term V ℒₒᵣ)
    (h : Γ ⊢[𝓣open] ∀' M) : Γ ⊢[𝓣open] M.subst ![t] := by
  classical
  have hx : 𝓣open ⊢ (∀' M) ➝ M.subst ![t] := by
    apply C!_of_CNN!
    apply deduct'!
    have h' : [∼(M.subst ![t])] ⊢[𝓣open] (∼M).subst ![t] := by
      rw [Bootstrapping.Semiformula.substs_neg (L:=ℒₒᵣ)]
      exact FiniteContext.by_axm!
    simpa using ctxExIntro (∼M) t h' 
  exact (of'! hx) ⨀ h

theorem native_ctx_ex_elim {Γ : List (F V 0)} {C : F V 0} {M : F V 1}
    (hM : Γ ⊢[𝓣open] ∃' M)
    (h : (M.free :: Γ.map (fun f : F V 0 => f.shift)) ⊢[𝓣open] C.shift) :
    Γ ⊢[𝓣open] C := by
  classical
  suffices hImp : Γ ⊢[𝓣open] (∃' M) ➝ C from hImp ⨀ hM
  apply C!_of_CNN!
  have hCont : Γ.map (fun a : F V 0 => a.shift) ⊢[𝓣open] (∼C).shift ➝ (∼M).free := by
    have hh : Γ.map (fun a : F V 0 => a.shift) ⊢[𝓣open] M.free ➝ C.shift := FiniteContext.deduct! h
    have hh' : Γ.map (fun a : F V 0 => a.shift) ⊢[𝓣open] ∼C.shift ➝ ∼M.free := Entailment.contra! hh
    simpa [Bootstrapping.Semiformula.free] using hh'
  have hAll := TProof.generalize! (Γ:=∼C :: Γ) (φ:=∼M) (by simpa using (deductInv! hCont))
  simpa using deduct! hAll

end
end PropSnd.NumeralRule.PositiveHistory
