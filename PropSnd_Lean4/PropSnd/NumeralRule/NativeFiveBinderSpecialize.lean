import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeFourBinderSpecialize

namespace PropSnd.NumeralRule.NativeProofNumeralSpecialize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem binderFold_split_five (d u x y z k : V) :
    (binderFold 5).eval ⟪d,?[u,x,y,z,k]⟫ =
      (binderFold 4).eval ⟪specializeState.eval ⟪d,u⟫,?[x,y,z,k]⟫ := by
  simp [binderFold]

theorem binderFold_five_target (d u x y z k : V) (p : F V 5) :
    π₂ ((binderFold 5).eval ⟪⟪d,(∀' ∀' ∀' ∀' ∀' p).val⟫,?[u,x,y,z,k]⟫) =
      (p.subst ![SNum k,SNum z,SNum y,SNum x,SNum u]).val := by
  let t : Bootstrapping.SemitermVec V ℒₒᵣ 1 0 := ![SNum u]
  let t₁ := Bootstrapping.SemitermVec.q t
  let t₂ := Bootstrapping.SemitermVec.q t₁
  let t₃ := Bootstrapping.SemitermVec.q t₂
  let t₄ := Bootstrapping.SemitermVec.q t₃
  let r : F V 4 := p.subst t₄
  rw [binderFold_split_five]
  set st : V := specializeState.eval ⟪⟪d,(∀' ∀' ∀' ∀' ∀' p).val⟫,u⟫ with hst
  have hs : π₂ st = (∀' ∀' ∀' ∀' r).val := by
    rw [hst]
    rw [specialize_target_typed u (∀' ∀' ∀' ∀' p) (by simp)]
    simp [r,t₄,t₃,t₂,t₁,t]
  have hcall (v : V) (g : F V 4) (hv : π₂ v = (∀' ∀' ∀' ∀' g).val) :
      π₂ ((binderFold 4).eval ⟪v,?[x,y,z,k]⟫) = (g.subst ![SNum k,SNum z,SNum y,SNum x]).val := by
    have he : v = ⟪π₁ v,(∀' ∀' ∀' ∀' g).val⟫ :=
      ((pair_unpair v).symm).trans (congrArg (fun y => ⟪π₁ v,y⟫) hv)
    exact (congrArg (fun v => π₂ ((binderFold 4).eval ⟪v,?[x,y,z,k]⟫)) he).trans
      (binderFold_four_target (π₁ v) x y z k g)
  have hr : (r.subst ![SNum k,SNum z,SNum y,SNum x]).val =
      (p.subst ![SNum k,SNum z,SNum y,SNum x,SNum u]).val := by
    dsimp only [r,t₄,t₃,t₂,t₁,t]
    simp only [Bootstrapping.Semiformula.substs_substs]
    congr 2
    funext i
    fin_cases i <;> simp [Bootstrapping.SemitermVec.q]
    change ((SNum u).bShift.bShift.bShift.bShift.subst
      (![SNum k,SNum z,SNum y,SNum x] : Bootstrapping.SemitermVec V ℒₒᵣ 4 0)) = SNum u
    rw [Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ),
      Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ),
      Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ)]
    have hTail : (((![SNum k,SNum z,SNum y,SNum x] ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ) =
        (![SNum x] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0) := by
      funext i
      fin_cases i
      rfl
    rw [show Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (![SNum k,SNum z,SNum y,SNum x] :
       Bootstrapping.SemitermVec V ℒₒᵣ 4 0))) = ![SNum x] from hTail]
    exact Bootstrapping.Semiterm.bShift_substs_sing _ _
  exact (hcall st r hs).trans hr

#print axioms binderFold_five_target
end
end PropSnd.NumeralRule.NativeProofNumeralSpecialize
