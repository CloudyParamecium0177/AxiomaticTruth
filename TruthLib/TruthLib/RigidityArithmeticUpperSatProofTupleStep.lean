import TruthLib.RigidityArithmeticUpperSatProofRawTuple
import TruthLib.RigidityArithmeticUpperSatProofParamContext

/-! The native tuple-unpacking step with a literal raw-vector
head/tail premise, lifted over every tail-binder by the verified
contextual existential block rule. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 750000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def rawTupleLen (k u : M) : Formula M ℒₒᵣ :=
  (⌜lenDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
    ![𝕹 k,Bootstrapping.Semiterm.fvar u]

noncomputable def rawTupleCons (u x t : M) : Formula M ℒₒᵣ :=
  (⌜adjoinDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst
    ![Bootstrapping.Semiterm.fvar u,Bootstrapping.Semiterm.fvar x,Bootstrapping.Semiterm.fvar t]

noncomputable def rawTupleHyp (k u x t : M) : Formula M ℒₒᵣ :=
  rawTupleCons u x t ⋏ rawTupleLen k t

theorem rawTupleLen_val (k u : M) :
    (rawTupleLen k u).val = subst ℒₒᵣ ?[numeral k,^&u] (⌜lenDef.val⌝ : M) := by
  simp [rawTupleLen,Sentence.quote_eq,Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.fvar]

theorem rawTupleCons_val (u x t : M) :
    (rawTupleCons u x t).val = subst ℒₒᵣ ?[^&u,^&x,^&t] (⌜adjoinDef.val⌝ : M) := by
  simp [rawTupleCons,Sentence.quote_eq,Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.fvar]

theorem rawTupleHyp_shift (k u x t : M) :
    (rawTupleHyp k u x t).shift = rawTupleHyp k (u+1) (x+1) (t+1) := by
  simp [rawTupleHyp,rawTupleCons,rawTupleLen,Bootstrapping.Semiformula.shift_substs,typed_quote_shift,
    Matrix.vecHead,Matrix.vecTail]

theorem rawTupleHyp_shiftBy (k u x t j : M) :
    shiftBy j (rawTupleHyp k u x t).val = (rawTupleHyp k (u+j) (x+j) (t+j)).val := by
  induction j using ISigma1.sigma1_succ_induction
  · simp only [rawTupleHyp,Bootstrapping.Semiformula.val_and,rawTupleCons_val,rawTupleLen_val]
    definability
  case zero => simp
  case succ j ih =>
    rw [shiftBy_succ,ih,←Bootstrapping.Semiformula.val_shift,rawTupleHyp_shift,add_assoc,add_assoc,add_assoc]

noncomputable def rawTupleDec (u : M) (a : Term M ℒₒᵣ) : Formula M ℒₒᵣ :=
  (⌜decGraph.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
    ![Bootstrapping.Semiterm.fvar u,a]

noncomputable def rawTupleDecConsStep : ArithmeticSemisentence 4 :=
  “u x t a. !adjoinDef.val u x t → !decGraph.val t a → !decGraph.val u ((x+a)*(x+a)+a+1)”

theorem tprovable_rawTupleDecConsStep (u x t : M) (a : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleCons u x t 🡒 rawTupleDec t a 🡒
      rawTupleDec u (pTerm (Bootstrapping.Semiterm.fvar x) a) := by
  have h := tprovable_subst_of_models (T := (𝗣𝗔 : ArithmeticTheory)) (φ := rawTupleDecConsStep)
    (by
      intro W _ _ e
      have hh (u x t a : W) : u = x ∷ t → t = dec a → u = dec (ppair x a) := by
        rintro rfl rfl
        exact (dec_ppair x a).symm
      have he (x a : W) : (x+a)*(x+a)+a+1 = ppair x a := rfl
      simpa [rawTupleDecConsStep,LogicalConnective.Prop.arrow_eq,he] using hh (e 0) (e 1) (e 2) (e 3))
    (![Bootstrapping.Semiterm.fvar u,Bootstrapping.Semiterm.fvar x,Bootstrapping.Semiterm.fvar t,a] :
      Bootstrapping.SemitermVec M ℒₒᵣ 4 0)
  simpa [rawTupleDecConsStep,rawTupleCons,rawTupleDec,typed_quote_rew_subst,
    Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail,pTerm] using h

noncomputable def rawTupleHead (k u : M) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  (⌜decGraph.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
    ![Bootstrapping.Semiterm.fvar u,pTerm (Bootstrapping.Semiterm.bvar 0) ((assignment k).bShift)]

private theorem rawTupleHead_val_generic (G : ArithmeticSemisentence 2) (k u : M) :
    ((⌜G⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst
      (![Bootstrapping.Semiterm.fvar u,pTerm (Bootstrapping.Semiterm.bvar 0) ((assignment k).bShift)] :
        Bootstrapping.SemitermVec M ℒₒᵣ 2 1)).val =
    subst ℒₒᵣ ?[^&u,pTermCode (^#0) (termBShift ℒₒᵣ (assignmentCode k))] (⌜G⌝ : M) := by
  rw [Bootstrapping.Semiformula.val_substs]
  congr 1

theorem rawTupleHead_val (k u : M) :
    (rawTupleHead k u).val = subst ℒₒᵣ ?[^&u,pTermCode (^#0) (termBShift ℒₒᵣ (assignmentCode k))]
        (⌜decGraph.val⌝ : M) := rawTupleHead_val_generic decGraph.val k u

theorem rawTupleHead_instantiate (k u x : M) :
    (rawTupleHead k u).subst ![Bootstrapping.Semiterm.fvar x] =
      rawTupleDec u (pTerm (Bootstrapping.Semiterm.fvar x) (assignment k)) := by
  simp [rawTupleHead,rawTupleDec,Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,
    Matrix.vecTail,pTerm,Bootstrapping.Semiterm.bShift_substs_sing]

theorem rawTupleDec_val (u : M) (a : Term M ℒₒᵣ) :
    (rawTupleDec u a).val = subst ℒₒᵣ ?[^&u,a.val] (⌜decGraph.val⌝ : M) := by
  simp [rawTupleDec,Sentence.quote_eq,Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.fvar]

private theorem tprovable_rawTuple_lift_inner (k u x t : M) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleHyp k u x t 🡒
      rawTupleDec t (assignment k) 🡒 (∃¹ rawTupleHead k u) := by
  have hS := tprovable_rawTupleDecConsStep u x t (assignment k)
  have hE := TProof.subst_imp_exs (T := (𝗣𝗔 : ArithmeticTheory))
    (rawTupleHead k u) (Bootstrapping.Semiterm.fvar x)
  rw [rawTupleHead_instantiate] at hE
  unfold rawTupleHyp
  generalize rawTupleCons u x t = C at hS ⊢
  generalize rawTupleLen k t = G
  generalize rawTupleDec t (assignment k) = A at hS ⊢
  generalize rawTupleDec u (pTerm (Bootstrapping.Semiterm.fvar x) (assignment k)) = B at hS hE
  generalize ((∃¹ rawTupleHead k u) : Formula M ℒₒᵣ) = R at hE ⊢
  cl_prover [hS,hE]

theorem provable_rawTuple_lift_step (k u x t : M) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (rawTupleHyp k u x t).val
        (imp ℒₒᵣ (qqExss (rawPackedMatrix k t) k)
          (qqExss (rawPackedMatrix (k+1) u) (k+1)))) := by
  have hp := rawPackedMatrix_scoped k t
  have hq : IsSemiformula ℒₒᵣ k (^∃ rawPackedMatrix (k+1) u) := IsSemiformula.exs.mpr (rawPackedMatrix_scoped (k+1) u)
  rw [qqExss_succ']
  apply native_qqExss_imp_context hp hq (rawTupleHyp k u x t)
  rw [rawTupleHyp_shiftBy,rawPackedMatrix_shiftBy,rawPackedMatrix_shiftBy_head,
    rawPackedMatrix_open,rawPackedMatrix_open_head]
  simpa only [Bootstrapping.Semiformula.val_imp, Bootstrapping.Semiformula.val_exs,
    rawTupleDec_val,val_assignment,rawTupleHead_val] using tprovable_iff_provable.mp
      (tprovable_rawTuple_lift_inner k (u+k) (x+k) (t+k))

end TruthLib.RigidityArithmeticUpper.SatBlock
