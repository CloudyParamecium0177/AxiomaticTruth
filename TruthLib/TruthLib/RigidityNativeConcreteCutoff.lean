import TruthLib.RigidityNativePAAxiomCertificate
import TruthLib.RigidityNativeSingleNumeralSubst
import TruthLib.RigidityReflectionNativePadding
import TruthLib.RigidityReflectionCoherentCutoff

namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] nativeSingleNumeralSubst scopedFormulaCertificate nativeDirectProofMatrix

def nativePAInstanceMatrix : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “K p c.
    ∃ n < K, ∃ F < K, ∃ G < K, !scopedFormulaCertificate F G n p ∧
    ∃ N < K, ∃ C < K, ∃ B < K, ∃ y < K, !nativeSingleNumeralSubst N C B c p y ∧
    ∃ d < K, ∃ W < K, !(nativeDirectProofMatrix nativePAAxiomCertificate) W d y”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem boundProofInstance (xs : List V) : ∃ B : V, ∀ x ∈ xs, x < B := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons t xs ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max t B + 1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | he
    · exact (le_max_left ..).trans_lt (lt_add_one _)
    · exact ((hB x he).le.trans (le_max_right ..)).trans_lt (lt_add_one _)

theorem nativePAInstanceMatrix_exact (p c : V) :
    (∃ K : V, V ⊧/![K,p,c] nativePAInstanceMatrix.val) ↔
       Provable 𝗣𝗔 (substNumeral p c) := by
  simp [nativePAInstanceMatrix,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]
  constructor
  · rintro ⟨K,n,_,F,_,G,_,hp,N,_,C,_,B,_,y,_,hy,d,_,W,_,hW⟩
    have hl := (scopedFormulaCertificate_iff n p).mp ⟨F,G,hp⟩
    have e := (nativeSingleNumeralSubst_exact c p y hl.isUFormula).mp ⟨N,C,B,hy⟩
    exact ⟨d,e ▸ (nativeDirectProofMatrix_exact 𝗣𝗔 _ nativePAAxiomCertificate_exact d y).mp ⟨W,hW⟩⟩
  · rintro ⟨d,hd⟩
    have hu : IsUFormula ℒₒᵣ p := by
      by_contra h
      have e : substNumeral p c = 0 := substs_not_uformula h
      have isF := hd.2.isFormulaSet
      rw [hd.1,e] at isF
      exact IsUFormula.not_zero (isF _ (by simp)).isUFormula
    let n := bv ℒₒᵣ p
    let y := substNumeral p c
    have hs : IsSemiformula ℒₒᵣ n p := hu.isSemiformula
    obtain ⟨F,G,hFG⟩ := (scopedFormulaCertificate_iff n p).mpr hs
    obtain ⟨N,C,B,hNCB⟩ := (nativeSingleNumeralSubst_exact c p y hu).mpr rfl
    obtain ⟨W,hW⟩ := (nativeDirectProofMatrix_exact 𝗣𝗔 _ nativePAAxiomCertificate_exact d y).mpr hd
    obtain ⟨K,hK⟩ := boundProofInstance [n,F,G,N,C,B,y,d,W]
    exact ⟨K,n,hK _ (by simp),F,hK _ (by simp),G,hK _ (by simp),hFG,
      N,hK _ (by simp),C,hK _ (by simp),B,hK _ (by simp),y,hK _ (by simp),hNCB,d,hK _ (by simp),
      W,hK _ (by simp),hW⟩

end

def concretePAInstanceCheck : NativePAInstanceCheck where
  matrix := nativePAInstanceMatrix
  exact := nativePAInstanceMatrix_exact

noncomputable def concreteCutoffNumbering : NativeCutoffNumbering where
  axiomCheck := concretePAInstanceCheck
  proofMatrix := nativeDirectProofMatrix (concretePAInstanceCheck.paddedAxiomRow)
  proof_exact := by
    intro V _ _ d p
    apply nativeDirectProofMatrix_exact
    intro q
    rw [concretePAInstanceCheck.paddedAxiomRow_exact]
    change _ ↔ V ⊧/![q] concretePAInstanceCheck.specifiedStageAxiomCh.val
    exact ((concretePAInstanceCheck.specifiedStageAxiom_defined (V := V)).iff (v := ![q])).symm

noncomputable abbrev concreteStageCut := concreteCutoffNumbering.stageCut
noncomputable abbrev concreteStageCon := concreteCutoffNumbering.stageCutCon

theorem concreteStageCut_PR :
    PrimrecPred (fun k : ℕ => ℕ ⊧/![k] concreteStageCut.val) :=
  concreteCutoffNumbering.stageCut_primrec

theorem concreteStageCut_Con :
    𝗜𝚺₁ ⊢ (concreteStageCon 🡘 concreteCutoffNumbering.theory.consistent.val) :=
  concreteCutoffNumbering.stageCutCon_equiv

theorem concreteStageCon_G2 :
    omega ⊬ concreteStageCon := concreteCutoffNumbering.omega_not_prove_stageCutCon

theorem concreteStageCut_no_standard_hit {V : Type} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k : ℕ) :
    ¬ (V ⊧/![(k : V)] concreteStageCut.val) :=
  concreteCutoffNumbering.stageCut_no_standard_hit k

#print axioms concreteStageCut_PR
#print axioms concreteStageCut_Con
#print axioms concreteStageCon_G2
#print axioms concreteStageCut_no_standard_hit
#print axioms nativePAInstanceMatrix_exact
#print axioms concreteCutoffNumbering
end TruthLib.RigidityFullReflection
