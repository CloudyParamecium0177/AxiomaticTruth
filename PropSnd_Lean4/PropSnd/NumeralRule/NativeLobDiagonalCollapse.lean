import PropSnd.NumeralRule.NativeLobDiagonalSyntax
import PropSnd.Hilbert.PADeltaOne
import Foundation.FirstOrder.Bootstrapping.DerivabilityCondition.EquationalTheory
import Foundation.Meta.ClProver

namespace PropSnd.NumeralRule.NativeLobDiagonalCollapse
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment LO.Entailment.FiniteContext
open scoped LO.FirstOrder.Arithmetic
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

set_option maxHeartbeats 2000000
/-- Logical reduction for a graph proved singleton by actual PA proofs.
The payload formula is arbitrary internally, not externally standard. -/
theorem collapse (G A : Bootstrapping.Semiformula V ℒₒᵣ 1)
    (t : Bootstrapping.Term V ℒₒᵣ) (ht : t.shift = t)
    (hg : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ G.subst ![t])
    (hf : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ ∀' (G ⭤ (t.bShift ≐ (Bootstrapping.Semiterm.bvar 0)))) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (∀' (G ➝ A)) ⭤ A.subst ![t] := by
  classical
  let T := (𝗣𝗔 : ArithmeticTheory).internalize V
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  let evar := (Bootstrapping.Semiterm.fvar 0 : Bootstrapping.Term V ℒₒᵣ)
  have hd : T ⊢ (∀' (G ➝ A)) ➝ A.subst ![t] := by
    have h := TProof.specializeWithCtxAux (T:=T) (C_id (∀' (G ➝ A))) t
    have h' : T ⊢ (∀' (G ➝ A)) ➝ G.subst ![t] ➝ A.subst ![t] := by
      simpa using Nonempty.intro h
    exact ⟨deduct' ((of h'.get ⨀ FiniteContext.id) ⨀ of hg.get)⟩
  have hu : T ⊢ G.free ➝ (t ≐ evar) := by
    have h := TProof.specialize_shift hf.get evar
    have h' : T ⊢ G.free ⭤ (t ≐ evar) := by
      simpa [Bootstrapping.Semiformula.free,evar,←Bootstrapping.Semiterm.bShift_shift_comm,ht]
        using Nonempty.intro h
    exact C_of_E_mp! h'
  have hr : T ⊢ (t ≐ evar) ➝ (A.subst ![t]).shift ➝ A.free := by
    simpa [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, ht]
      using Bootstrapping.Arithmetic.replace (𝗣𝗔 : ArithmeticTheory) A.shift t evar
  have hp : T ⊢ (A.subst ![t]).shift ➝ (G ➝ A).free := by
    simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_imp,
      Bootstrapping.Semiformula.substs_imp]
    change T ⊢ (A.subst ![t]).shift ➝ G.free ➝ A.free
    refine ⟨deduct' (deduct ?_)⟩
    have hG : [G.free,(A.subst ![t]).shift] ⊢[T]! G.free := byAxm₀
    have hA : [G.free,(A.subst ![t]).shift] ⊢[T]! (A.subst ![t]).shift := byAxm₁
    exact (of hr.get ⨀ (of hu.get ⨀ hG)) ⨀ hA
  have hp' : T ⊢ A.subst ![t] ➝ ∀' (G ➝ A) := ⟨TProof.generalizeAux hp.get⟩
  exact E!_intro_iff.mpr ⟨hd,hp'⟩

end PropSnd.NumeralRule.NativeLobDiagonalCollapse
