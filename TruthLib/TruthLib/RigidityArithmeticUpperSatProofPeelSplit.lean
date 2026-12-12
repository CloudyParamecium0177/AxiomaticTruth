import TruthLib.RigidityArithmeticUpperSatProofPeelGuard

/-! A native PA proof splits the last coordinate from a successful enlarged tuple. The new projected environment is explicitly the decode of the updated pair term. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 550000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def peelSplitBody (d : Bool) : ArithmeticSemisentence 8 :=
  “r y x v m t z w. !decGraph.val y ((x+t)*(x+t)+t+1) ∧ !(polarityGuard d) z w r v y m”

noncomputable def peelSplitLaw (d : Bool) : ArithmeticSemisentence 8 :=
  “V v m e t z w u. !(peelHeader d).val V v → !decGraph.val e t →
    !(polarityGuard d) z w u V e m → ∃ x y r, !(peelSplitBody d) r y x v m t z w”

theorem eval_peelSplitBody (d : Bool) (r y x v m t z w : M) :
    (M ⊧/![r,y,x,v,m,t,z,w] (peelSplitBody d)) ↔
      y = x ∷ dec t ∧ Transition (polarityBit d) v y r w z := by
  have h : (x+t)*(x+t)+t+1 = ppair x t := rfl
  simp [peelSplitBody,polarityGuard_iff,Matrix.comp_vecCons'',h]

theorem eval_peelSplitLaw (d : Bool) (s : Fin 8 → M) : M ⊧/s (peelSplitLaw d) := by
  have h (V v e t z w u : M) (hv : V=polarityBit d ∷ v) (he : e=dec t)
      (hg : Transition (polarityBit d) V e u w z) :
      ∃ x y r, y=x ∷ dec t ∧ Transition (polarityBit d) v y r w z := by
    subst V e
    obtain ⟨x,r,hr⟩ := transition_remove_one hg
    exact ⟨x,_,r,rfl,hr⟩
  simpa [peelSplitLaw,LogicalConnective.Prop.arrow_eq,peelHeader_iff,polarityGuard_iff,
    eval_peelSplitBody,Matrix.comp_vecCons''] using h (s 0) (s 1) (s 3) (s 4) (s 5) (s 6) (s 7)

noncomputable def liftThree (t : Term M ℒₒᵣ) : Bootstrapping.Semiterm M ℒₒᵣ 3 :=
  t.bShift.bShift.bShift

noncomputable def peelSplitMatrix (d : Bool) (v m : M) (t z w : Term M ℒₒᵣ) :
    Bootstrapping.Semiformula M ℒₒᵣ 3 :=
  (⌜peelSplitBody d⌝ : Bootstrapping.Semiformula M ℒₒᵣ 8).subst
    ![Bootstrapping.Semiterm.bvar 0,Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 2,
      𝕹 v,𝕹 m,liftThree t,liftThree z,liftThree w]

theorem tprovable_peel_split (d : Bool) (v m : M) (e t z w u : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode e t 🡒
      shellGuardAt d (peelHead d v) m e z w u 🡒 (∃¹ ∃¹ ∃¹ peelSplitMatrix d v m t z w) := by
  have h := tprovable_subst_of_PA_models (F:=peelSplitLaw d) (fun _ _ _ s => eval_peelSplitLaw d s)
    (![𝕹 (peelHead d v),𝕹 v,𝕹 m,e,t,z,w,u] : Bootstrapping.SemitermVec M ℒₒᵣ 8 0)
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⌜(peelHeader d).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 (peelHead d v),𝕹 v] 🡒
      nativeDecode e t 🡒 shellGuardAt d (peelHead d v) m e z w u 🡒
        (∃¹ ∃¹ ∃¹ peelSplitMatrix d v m t z w) := by
    simpa [peelSplitLaw,nativeDecode,shellGuardAt,peelSplitMatrix,liftThree,typed_quote_rew_subst,
      Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q,Matrix.vecHead,Matrix.vecTail] using h
  exact h' ⨀ tprovable_peelHeader d v

theorem peelSplitMatrix_shift (d : Bool) (v m : M) (t z w : Term M ℒₒᵣ) :
    (peelSplitMatrix d v m t z w).shift = peelSplitMatrix d v m t.shift z.shift w.shift := by
  simp [peelSplitMatrix,liftThree,Bootstrapping.Semiformula.shift_substs,typed_quote_shift,
    Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.bShift_shift_comm]

private theorem emptySubst (e : Term M ℒₒᵣ) (w : Bootstrapping.SemitermVec M ℒₒᵣ 0 0) :
    e.subst w = e := by rw [show w = ![] from Subsingleton.elim _ _]; simp

theorem peelSplitMatrix_subst (d : Bool) (v m : M) (t z w r y x : Term M ℒₒᵣ) :
    (peelSplitMatrix d v m t z w).subst ![r,y,x] =
      (nativeDecode y (pTerm x t) ⋏ shellGuardAt d v m y z w r) := by
  simp [peelSplitMatrix,liftThree,peelSplitBody,nativeDecode,pTerm,shellGuardAt,typed_quote_rew_subst,
    Bootstrapping.Semiformula.substs_substs,Bootstrapping.Semiterm.bShift_substs_succ,emptySubst,
    Matrix.vecHead,Matrix.vecTail]

end TruthLib.RigidityArithmeticUpper.SatBlock
