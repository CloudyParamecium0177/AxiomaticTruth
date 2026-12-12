import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.NativeFiveBinderSpecialize

namespace PropSnd.NumeralRule.NativeProofNumeralSpecialize
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem binderFold_split_six (d u x y z k v : V) :
    (binderFold 6).eval ⟪d,?[u,x,y,z,k,v]⟫ =
      (binderFold 5).eval ⟪specializeState.eval ⟪d,u⟫,?[x,y,z,k,v]⟫ := by
  simp [binderFold]

theorem binderFold_six_target (d u x y z k v : V) (p : F V 6) :
    π₂ ((binderFold 6).eval ⟪⟪d,(∀' ∀' ∀' ∀' ∀' ∀' p).val⟫,?[u,x,y,z,k,v]⟫) =
      (p.subst ![SNum v,SNum k,SNum z,SNum y,SNum x,SNum u]).val := by
  let t : Bootstrapping.SemitermVec V ℒₒᵣ 1 0 := ![SNum u]
  let t₁ := Bootstrapping.SemitermVec.q t
  let t₂ := Bootstrapping.SemitermVec.q t₁
  let t₃ := Bootstrapping.SemitermVec.q t₂
  let t₄ := Bootstrapping.SemitermVec.q t₃
  let t₅ := Bootstrapping.SemitermVec.q t₄
  let r : F V 5 := p.subst t₅
  rw [binderFold_split_six]
  set st : V := specializeState.eval ⟪⟪d,(∀' ∀' ∀' ∀' ∀' ∀' p).val⟫,u⟫ with hst
  have hs : π₂ st = (∀' ∀' ∀' ∀' ∀' r).val := by
    rw [hst]
    rw [specialize_target_typed u (∀' ∀' ∀' ∀' ∀' p) (by simp)]
    simp [r,t₅,t₄,t₃,t₂,t₁,t]
  have hcall (v' : V) (g : F V 5) (hv : π₂ v' = (∀' ∀' ∀' ∀' ∀' g).val) :
      π₂ ((binderFold 5).eval ⟪v',?[x,y,z,k,v]⟫) = (g.subst ![SNum v,SNum k,SNum z,SNum y,SNum x]).val := by
    have he : v' = ⟪π₁ v',(∀' ∀' ∀' ∀' ∀' g).val⟫ :=
      ((pair_unpair v').symm).trans (congrArg (fun y => ⟪π₁ v',y⟫) hv)
    exact (congrArg (fun v' => π₂ ((binderFold 5).eval ⟪v',?[x,y,z,k,v]⟫)) he).trans
      (binderFold_five_target (π₁ v') x y z k v g)
  have hr : (r.subst ![SNum v,SNum k,SNum z,SNum y,SNum x]).val =
      (p.subst ![SNum v,SNum k,SNum z,SNum y,SNum x,SNum u]).val := by
    dsimp only [r,t₅,t₄,t₃,t₂,t₁,t]
    simp only [Bootstrapping.Semiformula.substs_substs]
    congr 2
    funext i
    fin_cases i <;> simp [Bootstrapping.SemitermVec.q]
    change ((SNum u).bShift.bShift.bShift.bShift.bShift.subst
      (![SNum v,SNum k,SNum z,SNum y,SNum x] : Bootstrapping.SemitermVec V ℒₒᵣ 5 0)) = SNum u
    rw [Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ),
      Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ),
      Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ),
      Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ)]
    have hTail : ((((![SNum v,SNum k,SNum z,SNum y,SNum x] ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ) =
        (![SNum x] : Bootstrapping.SemitermVec V ℒₒᵣ 1 0) := by
      funext i
      fin_cases i
      rfl
    rw [show Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (Matrix.vecTail (![SNum v,SNum k,SNum z,SNum y,SNum x] :
       Bootstrapping.SemitermVec V ℒₒᵣ 5 0)))) = ![SNum x] from hTail]
    exact Bootstrapping.Semiterm.bShift_substs_sing _ _
  exact (hcall st r hs).trans hr

#print axioms binderFold_six_target
end
end PropSnd.NumeralRule.NativeProofNumeralSpecialize
