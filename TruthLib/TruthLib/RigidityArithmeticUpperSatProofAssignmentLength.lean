import TruthLib.RigidityArithmeticUpperSatProofBase

/-! A PA proof for the value of the actual tuple term used at an
arbitrary internal block length. The term is AlphaCentauri's exact
assignmentCode k with source free variables 0,...,k-1, not a term
chosen by external induction on a standard list. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def assignmentLengthDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “k a. ∃ s, !decGraph s a ∧ !lenDef k s”

@[simp] theorem assignmentLengthDef_iff (k a : M) :
    (M ⊧/![k,a] assignmentLengthDef.val) ↔ k = len (dec a) := by
  simp [assignmentLengthDef,Matrix.comp_vecCons'']

noncomputable def nativeAssignmentLength (k : M) : Formula M ℒₒᵣ :=
  (⌜assignmentLengthDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 k,assignment k]

theorem nativeAssignmentLength_val (k : M) :
    (nativeAssignmentLength k).val =
      subst ℒₒᵣ ?[numeral k,assignmentCode k] (⌜assignmentLengthDef.val⌝ : M) := by
  simp [nativeAssignmentLength,Sentence.quote_eq,Matrix.vecHead,Matrix.vecTail]

noncomputable def assignmentLengthStep : ArithmeticSemisentence 4 :=
  “k a x k'. k+1 = k' → !assignmentLengthDef.val k a →
    !assignmentLengthDef.val k' ((x+a)*(x+a)+a+1)”

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem arithmetic_pair_term (x a : M) :
    (x+a)*(x+a)+a+1 = ppair x a := rfl

theorem tprovable_nativeAssignmentLength (k : M) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeAssignmentLength k := by
  have he (k : M) : ((𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeAssignmentLength k) ↔
      Provable (𝗣𝗔 : ArithmeticTheory)
        (subst ℒₒᵣ ?[numeral k,assignmentCode k] (⌜assignmentLengthDef.val⌝ : M)) := by
    rw [tprovable_iff_provable,nativeAssignmentLength_val]
  apply (he k).mpr
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    apply (he 0).mp
    have hz := tprovable_subst_numeral_of_sigma1 (T := (𝗣𝗔 : ArithmeticTheory)) assignmentLengthDef
      (w := ![(0:M),0]) (by simp)
    rw [numeral_vec_two] at hz
    simpa [nativeAssignmentLength,assignment_zero] using hz
  case succ k ih =>
    have hI := TProof.shift! ((he k).mpr ih)
    have hS := tprovable_subst_of_models (T := (𝗣𝗔 : ArithmeticTheory)) (φ := assignmentLengthStep)
      (by
        intro W _ _ a
        have hh (k b x j : W) : k+1=j → k=len (dec b) → j=len (dec (ppair x b)) := by
          rintro rfl rfl
          simp
        have hEval (k b : W) : assignmentLengthDef.val.Eval ![k,b] Empty.elim ↔ k = len (dec b) := by
          simp [assignmentLengthDef,Matrix.comp_vecCons'']
        simpa [assignmentLengthStep,LogicalConnective.Prop.arrow_eq,arithmetic_pair_term,hEval] using
          hh (a 0) (a 1) (a 2) (a 3))
      (![𝕹 k,(assignment k).shift,Bootstrapping.Semiterm.fvar 0,𝕹 (k+1)] :
        Bootstrapping.SemitermVec M ℒₒᵣ 4 0)
    have hEq (t u : Term M ℒₒᵣ) : Bootstrapping.Semiformula.equal t u = (t ≐ u) := by
      apply Bootstrapping.Semiformula.ext
      simp [Bootstrapping.Semiformula.equal,Bootstrapping.Semiterm.equals,quote_rel_def]
    have hn := Bootstrapping.Arithmetic.numeral_add (𝗣𝗔 : ArithmeticTheory) k 1
    have hS' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
        (𝕹 k + 𝕹 1 ≐ 𝕹(k+1)) 🡒
          ((⌜assignmentLengthDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
            ![𝕹 k,(assignment k).shift] 🡒 nativeAssignmentLength (k+1)) := by
      rw [nativeAssignmentLength,assignment_succ]
      simpa [assignmentLengthStep,typed_quote_rew_subst,Bootstrapping.Semiformula.substs_substs,
        Matrix.vecHead,Matrix.vecTail,pTerm,hEq] using hS
    have hR := hS' ⨀ hn
    have hI' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
        (⌜assignmentLengthDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 k,(assignment k).shift] := by
      simpa [nativeAssignmentLength,Bootstrapping.Semiformula.shift_substs,typed_quote_shift,
        Matrix.vecHead,Matrix.vecTail] using hI
    exact (he (k+1)).mp (hR ⨀ hI')

theorem provable_nativeAssignmentLength (k : M) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (subst ℒₒᵣ ?[numeral k,assignmentCode k] (⌜assignmentLengthDef.val⌝ : M)) := by
  rw [←nativeAssignmentLength_val]
  exact tprovable_iff_provable.mp (tprovable_nativeAssignmentLength k)

end TruthLib.RigidityArithmeticUpper.SatBlock
