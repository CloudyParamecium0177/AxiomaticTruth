import TruthLib.RigidityArithmeticUpperSatProofTupleStep
import TruthLib.RigidityArithmeticUpperSatProofDecodedExists

/-! Actual PA bounded-matrix certificate on a raw assignment vector.
The vector is related to the literally generated tuple term by the
native decoder graph. This is the concrete matrix input needed to
exercise arbitrary block packing, not a model-satisfaction theorem. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 500000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def rawBoundedCompare : ArithmeticSemisentence 3 :=
  “u a p. !decGraph.val u a → (!psatDef.val a p ↔ !boundedSatisfied.sigma.val u p)”

theorem tprovable_rawBoundedCompare (u p : M) (a : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleDec u a 🡒
      (psatF a p 🡘 nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar u)) := by
  have h := tprovable_subst_of_models (T := (𝗣𝗔 : ArithmeticTheory)) (φ := rawBoundedCompare)
    (by
      intro W _ _ e
      have hb (u p : W) : (W ⊧/![u,p] boundedSatisfied.sigma.val) ↔ BoundedSatisfied u p :=
        (BoundedSatisfied.defined (V := W)).iff_delta_sigma
      have he (u a p : W) : u = dec a → (BoundedSatisfied (dec a) p ↔ BoundedSatisfied u p) := by
        rintro rfl
        rfl
      simpa [rawBoundedCompare,LogicalConnective.Prop.arrow_eq,LogicalConnective.Prop.iff_eq,
        Matrix.comp_vecCons'',hb] using he (e 0) (e 1) (e 2))
    (![Bootstrapping.Semiterm.fvar u,a,𝕹 p] : Bootstrapping.SemitermVec M ℒₒᵣ 3 0)
  simpa [rawBoundedCompare,rawTupleDec,psatF,nativeRawBoundedSat,typed_quote_rew_subst,
    Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] using h

theorem tprovable_boundedMatrix_raw {k p u : M}
    (hp : (ℒₒᵣ).IsSemisentence k p) (hb : IsBounded p) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleDec u (assignment k) 🡒
      (instFormula k p hp.isSemiformula 🡘 nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar u)) := by
  have hI := (tprovable_instFormula_iff (T := (𝗣𝗔 : ArithmeticTheory)) hp.isSemiformula).mpr
    (provable_iff_psat_of_isBounded (T := (𝗣𝗔 : ArithmeticTheory)) (k+p) p hb k le_self_add le_rfl hp)
  have hS := tprovable_rawBoundedCompare u p (assignment k)
  generalize instFormula k p hp.isSemiformula = P at hI ⊢
  generalize psatF (assignment k) p = A at hI hS
  generalize rawTupleDec u (assignment k) = C at hS ⊢
  generalize nativeRawBoundedSat p (Bootstrapping.Semiterm.fvar u) = Q at hS ⊢
  cl_prover [hI,hS]

end TruthLib.RigidityArithmeticUpper.SatBlock
