import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import PropSnd.NumeralRule.NativeProofNumeralSpecialize

namespace PropSnd.NumeralRule.NativeProofNumeralSpecialize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem binderFold_split_four (d u x y z : V) :
    (binderFold 4).eval ⟪d,?[u,x,y,z]⟫ =
      (binderFold 3).eval ⟪specializeState.eval ⟪d,u⟫,?[x,y,z]⟫ := by
  simp [binderFold]

theorem binderFold_four_target (d u x y z : V) (p : F V 4) :
    π₂ ((binderFold 4).eval ⟪⟪d,(∀' ∀' ∀' ∀' p).val⟫,?[u,x,y,z]⟫) =
      (p.subst ![SNum z,SNum y,SNum x,SNum u]).val := by
  let t : Bootstrapping.SemitermVec V ℒₒᵣ 1 0 := ![SNum u]
  let t₁ := Bootstrapping.SemitermVec.q t
  let t₂ := Bootstrapping.SemitermVec.q t₁
  let t₃ := Bootstrapping.SemitermVec.q t₂
  let r : F V 3 := p.subst t₃
  rw [binderFold_split_four]
  set st : V := specializeState.eval ⟪⟪d,(∀' ∀' ∀' ∀' p).val⟫,u⟫ with hst
  have hs : π₂ st = (∀' ∀' ∀' r).val := by
    rw [hst]
    rw [specialize_target_typed u (∀' ∀' ∀' p) (by simp)]
    simp [r,t₃,t₂,t₁,t]
  have hcall (v : V) (g : F V 3) (hv : π₂ v = (∀' ∀' ∀' g).val) :
      π₂ ((binderFold 3).eval ⟪v,?[x,y,z]⟫) = (g.subst ![SNum z,SNum y,SNum x]).val := by
    have he : v = ⟪π₁ v,(∀' ∀' ∀' g).val⟫ :=
      ((pair_unpair v).symm).trans (congrArg (fun y => ⟪π₁ v,y⟫) hv)
    exact (congrArg (fun v => π₂ ((binderFold 3).eval ⟪v,?[x,y,z]⟫)) he).trans
      (binderFold_three_target (π₁ v) x y z g)
  have hr : (r.subst ![SNum z,SNum y,SNum x]).val =
      (p.subst ![SNum z,SNum y,SNum x,SNum u]).val := by
    dsimp only [r,t₃,t₂,t₁,t]
    simp only [Bootstrapping.Semiformula.substs_substs]
    congr 2
    funext i
    fin_cases i <;> simp [Bootstrapping.SemitermVec.q]
    change ((SNum u).bShift.bShift.bShift.subst
      (![SNum z,SNum y,SNum x] : Bootstrapping.SemitermVec V ℒₒᵣ 3 0)) = SNum u
    rw [Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ),
      Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ)]
    have hTail : ((![SNum z,SNum y,SNum x] ∘ Fin.succ) ∘ Fin.succ) =
        (![SNum x] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0) := by
      funext i
      fin_cases i
      rfl
    rw [show Matrix.vecTail (Matrix.vecTail (![SNum z,SNum y,SNum x] :
       Bootstrapping.SemitermVec V ℒₒᵣ 3 0)) = ![SNum x] from hTail]
    exact Bootstrapping.Semiterm.bShift_substs_sing _ _
  exact (hcall st r hs).trans hr

#print axioms binderFold_four_target
end
end PropSnd.NumeralRule.NativeProofNumeralSpecialize

