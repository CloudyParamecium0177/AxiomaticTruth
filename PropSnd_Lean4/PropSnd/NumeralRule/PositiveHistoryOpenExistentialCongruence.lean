import PropSnd.NumeralRule.PositiveHistoryOpenSuccessor
import PropSnd.NumeralRule.WitnessTupleTypedPrepend

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open LO.Entailment.FiniteContext
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance openExDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣" => (𝗣𝗔 : ArithmeticTheory).internalize V
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

open private ctxExIntro from PropSnd.NumeralRule.WitnessTupleTypedPrepend in
/-- Native existential monotonicity in an open context. Free names of
the target are shifted, not accidentally identified with the witness. -/
theorem native_open_ex_mono {Γ : List (F V 0)} {P Q : F V 1}
    (h : (P.free :: Γ.map (fun a : F V 0 => a.shift)) ⊢[𝓣] Q.free) :
    Γ ⊢[𝓣] (∃' P) ➝ (∃' Q) := by
  classical
  let C := ∃' Q
  have hInst : (P.free :: Γ.map (fun a : F V 0 => a.shift)) ⊢[𝓣] C.shift := by
    rw [show C.shift=∃' Q.shift by simp [C]]
    exact ctxExIntro Q.shift (Bootstrapping.Semiterm.fvar 0) h
  apply C!_of_CNN!
  have hCont : Γ.map (fun a : F V 0 => a.shift) ⊢[𝓣] (∼C).shift ➝ (∼P).free := by
    have hImp : Γ.map (fun a : F V 0 => a.shift) ⊢[𝓣] P.free ➝ C.shift :=
      FiniteContext.deduct! hInst
    have hContra : Γ.map (fun a : F V 0 => a.shift) ⊢[𝓣] ∼C.shift ➝ ∼P.free :=
      Entailment.contra! hImp
    simpa [Bootstrapping.Semiformula.free] using hContra
  have hAll := TProof.generalize! (Γ:=∼C :: Γ) (φ:=∼P)
    (by simpa using (deductInv! hCont))
  simpa [C] using deduct! hAll

/-- Nonstandard-code existential body transport where only the terminal
conjunct changes. The shared query is literally the same matrix. -/
theorem native_terminal_replace {Γ : List (F V 0)} {P Q H : F V 1}
    (h : Γ.map (fun a : F V 0 => a.shift) ⊢[𝓣] P.free ➝ Q.free) :
    Γ ⊢[𝓣] (∃' (P ⋏ H)) ➝ (∃' (Q ⋏ H)) := by
  classical
  apply native_open_ex_mono
  have hs : (P ⋏ H).free = P.free ⋏ H.free := by simp [Bootstrapping.Semiformula.free]
  have ht : (Q ⋏ H).free = Q.free ⋏ H.free := by simp [Bootstrapping.Semiformula.free]
  rw [hs,ht]
  have hp : ((P.free ⋏ H.free) :: Γ.map (fun a : F V 0 => a.shift)) ⊢[𝓣] P.free ⋏ H.free :=
    FiniteContext.by_axm!
  have hh : ((P.free ⋏ H.free) :: Γ.map (fun a : F V 0 => a.shift)) ⊢[𝓣] P.free ➝ Q.free :=
    FiniteContext.weakening! (fun _ hh => List.mem_cons_of_mem _ hh) h
  exact K!_intro (hh ⨀ (and₁! ⨀ hp)) (and₂! ⨀ hp)

end
end PropSnd.NumeralRule.PositiveHistory
