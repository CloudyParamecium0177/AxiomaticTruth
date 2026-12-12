import TruthLib.RigidityTermVectorCertificate
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
import Foundation.FirstOrder.Arithmetic.HFS.PRF

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] vectorCertificate binderLiftCertificate
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

def substRowAtom : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “C B w p y. (∃ k < p, ∃ R < p, ∃ v < p, ∃ u < B, ∃ A < B, ∃ K < B, ∃ H < B,
      !qqRelDef p k R v ∧ !vectorCertificate A K H 0 w v u ∧ !qqRelDef y k R u) ∨ (∃ k < p, ∃ R < p, ∃ v < p, ∃ u < B, ∃ A < B, ∃ K < B, ∃ H < B,
      !qqNRelDef p k R v ∧ !vectorCertificate A K H 0 w v u ∧ !qqNRelDef y k R u)”


section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem substAtom_pos (C B w k R v y : V)
    (hv : IsUTermVec ℒₒᵣ k v)
    (h : V ⊧/![C,B,w,^rel k R v,y] substRowAtom.val) :
    y = ^rel k R (termSubstVec ℒₒᵣ k w v) := by
  simp [substRowAtom, Semiformula.Evalb, qqRel, qqNRel] at h
  obtain ⟨u,_,A,_,K,_,H,_,he,h'⟩ := h.2.2.2
  have hvec : V ⊧/![A,K,H,0,w,v,u] vectorCertificate.val := by
    unfold Semiformula.Evalb
    convert he using 2
    simp [funext_iff, Fin.forall_fin_succ, Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton]
    change (0 : V) = 0
    rfl
  have e := (termSubstVecCertificate_iff k w v u hv).mp ⟨A,K,H,hvec⟩
  exact h'.trans (by rw [e]; rfl)

#print axioms substAtom_pos
end
end TruthLib.RigidityFullReflection
