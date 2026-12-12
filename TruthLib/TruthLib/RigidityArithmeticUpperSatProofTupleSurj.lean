import TruthLib.RigidityArithmeticUpperSatProofTupleStep

/-! Reverse tuple packing at actual native PA proof codes. The
surjectivity assertion compares the decoded raw vector, never the
numerical representation of a possibly noncanonical packed input. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 800000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def rawTupleDestrBody : ArithmeticSemisentence 4 :=
  “t h k u. !adjoinDef.val u h t ∧ !lenDef.val k t”

noncomputable def rawTupleDestrTemplate : ArithmeticSemisentence 3 :=
  “k j u. k+1=j → !lenDef.val j u → ∃ h t, !rawTupleDestrBody t h k u”

noncomputable def rawTupleNativeDestr (k u : M) : Bootstrapping.Semiformula M ℒₒᵣ 2 :=
  (⌜rawTupleDestrBody⌝ : Bootstrapping.Semiformula M ℒₒᵣ 4).subst
    ![Bootstrapping.Semiterm.bvar 0,Bootstrapping.Semiterm.bvar 1,𝕹 k,Bootstrapping.Semiterm.fvar u]

theorem tprovable_rawTupleDestr (k u : M) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleLen (k+1) u 🡒 (∃¹^[2] rawTupleNativeDestr k u) := by
  have h := tprovable_subst_of_models (T := (𝗣𝗔 : ArithmeticTheory)) (φ := rawTupleDestrTemplate)
    (by
      intro W _ _ e
      have hs (k j u : W) : k+1=j → j = len u → ∃ h t, u = h ∷ t ∧ k = len t := by
        rintro rfl hu
        rcases nil_or_adjoin u with rfl | ⟨h,t,rfl⟩
        · simp at hu
        · exact ⟨h,t,rfl,by simpa using hu⟩
      simpa [rawTupleDestrTemplate,rawTupleDestrBody,LogicalConnective.Prop.arrow_eq,Matrix.comp_vecCons''] using
        hs (e 0) (e 1) (e 2))
    (![𝕹 k,𝕹 (k+1),Bootstrapping.Semiterm.fvar u] : Bootstrapping.SemitermVec M ℒₒᵣ 3 0)
  have eq := Bootstrapping.Arithmetic.numeral_add (𝗣𝗔 : ArithmeticTheory) k 1
  have hEq (a b : Term M ℒₒᵣ) : Bootstrapping.Semiformula.equal a b = (a ≐ b) := by
    apply Bootstrapping.Semiformula.ext
    simp [Bootstrapping.Semiformula.equal,Bootstrapping.Semiterm.equals]
  have hh : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (𝕹 k + 𝕹 1 ≐ 𝕹(k+1)) 🡒 rawTupleLen (k+1) u 🡒 (∃¹^[2] rawTupleNativeDestr k u) := by
    simpa [rawTupleDestrTemplate,rawTupleNativeDestr,rawTupleLen,typed_quote_rew_subst,
      Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail,exsItr_succ,
      Bootstrapping.SemitermVec.q,hEq] using h
  exact hh ⨀ eq

theorem rawTupleNativeDestr_open (k u : M) :
    ((Bootstrapping.Semiformula.shift^[2] (rawTupleNativeDestr k u)).subst
      (fun i => Bootstrapping.Semiterm.fvar (i:M))) = rawTupleHyp k (u+2) (1:M) 0 := by
  have hw : (fun i : Fin 2 => (Bootstrapping.Semiterm.fvar (i:M) : Term M ℒₒᵣ)) =
      ![Bootstrapping.Semiterm.fvar 0,Bootstrapping.Semiterm.fvar 1] := by
    funext i
    refine Fin.cases (by simp) (fun j => ?_) i
    have hj : j = 0 := Fin.eq_zero j
    subst j
    simp
  rw [hw]
  simp [rawTupleNativeDestr,rawTupleDestrBody,rawTupleHyp,rawTupleCons,rawTupleLen,
    Function.iterate_succ_apply',Bootstrapping.Semiformula.shift_substs,
    typed_quote_shift,typed_quote_rew_subst,Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead,Matrix.vecTail,add_assoc,show (1:M)+1=2 by norm_num]

noncomputable def rawTupleBlock (k u : M) : Formula M ℒₒᵣ :=
  ⟨qqExss (rawPackedMatrix k u) k,
   IsSemiformula.qqExss (by simpa using rawPackedMatrix_scoped k u)⟩

@[simp] theorem rawTupleBlock_val (k u : M) : (rawTupleBlock k u).val = qqExss (rawPackedMatrix k u) k := rfl

theorem rawTupleBlock_shift (k u : M) :
    (rawTupleBlock k u).shift = rawTupleBlock k (u+1) := by
  apply Bootstrapping.Semiformula.ext
  rw [Bootstrapping.Semiformula.val_shift,rawTupleBlock_val,rawTupleBlock_val,
    shift_qqExss (rawPackedMatrix_scoped k u).isUFormula,rawPackedMatrix_shift]

noncomputable def rawTupleZeroTemplate : ArithmeticSemisentence 1 :=
  “u. !lenDef.val 0 u → !decGraph.val u 0”

theorem tprovable_rawTuple_surj_zero (u : M) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleLen 0 u 🡒 rawTupleBlock 0 u := by
  have h := tprovable_subst_of_models (T := (𝗣𝗔 : ArithmeticTheory)) (φ := rawTupleZeroTemplate)
    (by
      intro W _ _ e
      simp [rawTupleZeroTemplate,LogicalConnective.Prop.arrow_eq,eq_comm]
      exact fun h => (len_zero_iff_eq_nil.mp h.symm).symm)
    (![Bootstrapping.Semiterm.fvar u] : Bootstrapping.SemitermVec M ℒₒᵣ 1 0)
  have hB : rawTupleBlock (0:M) u = rawTupleDec u (𝕹 0) := by
    apply Bootstrapping.Semiformula.ext
    rw [rawTupleBlock_val,qqExss_zero,rawPackedMatrix,boundAssignmentCode_zero,rawTupleDec_val]
    rfl
  rw [hB]
  simpa [rawTupleZeroTemplate,rawTupleLen,rawTupleDec,typed_quote_rew_subst,
    Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] using h

theorem tprovable_rawTuple_surj_succ (k u : M)
    (ih : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleLen k (0:M) 🡒 rawTupleBlock k 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleLen (k+1) u 🡒 rawTupleBlock (k+1) u := by
  have he : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleHyp k (u+2) (1:M) 0 🡒
      rawTupleBlock (k+1) (u+2) := by
    have hL : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleHyp k (u+2) (1:M) 0 🡒
        rawTupleBlock k 0 🡒 rawTupleBlock (k+1) (u+2) :=
      tprovable_iff_provable.mpr (provable_rawTuple_lift_step k (u+2) 1 0)
    unfold rawTupleHyp at hL ⊢
    generalize rawTupleCons (u+2) 1 0 = C at hL ⊢
    generalize rawTupleLen k 0 = G at ih hL ⊢
    generalize rawTupleBlock k 0 = P at ih hL ⊢
    generalize rawTupleBlock (k+1) (u+2) = Q at hL ⊢
    cl_prover [ih,hL]
  have hs : (Bootstrapping.Semiformula.shift^[2] (rawTupleBlock (k+1) u)) = rawTupleBlock (k+1) (u+2) := by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_zero_apply,
      rawTupleBlock_shift,rawTupleBlock_shift,add_assoc]
    rw [show (1:M)+1=2 by norm_num]
  have hm : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      ((Bootstrapping.Semiformula.shift^[2] (rawTupleNativeDestr k u)).subst
        (fun i => Bootstrapping.Semiterm.fvar (i:M))) 🡒
        (Bootstrapping.Semiformula.shift^[2] (rawTupleBlock (k+1) u)) := by
    rw [rawTupleNativeDestr_open,hs]
    exact he
  have h := tprovable_exsItr_imp_of_free (k := 2) hm
  exact C_trans (tprovable_rawTupleDestr k u) h

theorem tprovable_rawTuple_surj (k u : M) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ rawTupleLen k u 🡒 rawTupleBlock k u := by
  have step : ∀ k : M, Provable (𝗣𝗔 : ArithmeticTheory)
      (imp ℒₒᵣ (rawTupleLen k (0:M)).val (rawTupleBlock k 0).val) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · simp only [rawTupleLen_val,rawTupleBlock_val,rawPackedMatrix]
      definability
    case zero => exact tprovable_iff_provable.mp (tprovable_rawTuple_surj_zero 0)
    case succ k ih => exact tprovable_iff_provable.mp (tprovable_rawTuple_surj_succ k 0
      (tprovable_iff_provable.mpr ih))
  rcases zero_or_succ k with rfl | ⟨k,rfl⟩
  · exact tprovable_rawTuple_surj_zero u
  · exact tprovable_rawTuple_surj_succ k u (tprovable_iff_provable.mpr (step k))

end TruthLib.RigidityArithmeticUpper.SatBlock
