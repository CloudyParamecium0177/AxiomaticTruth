import TruthLib.RigidityArithmeticUpperSatReadout

/-! Actual semantic unfolding of one internal block reader step in the
full Cut relative model. Its tuple variables range over the quotient,
not over source PA codes. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.RelativeHenkin
open TruthLib.RigidityArithmeticUpper.CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (U : Theory CutLanguage.L) [U.Δ₁] [𝗘𝗤 CutLanguage.L ⪯ U]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
local notation "D" => RelativeDomain U ι hι ind oracle
local notation "H" => RelativeHenkinSet U ι hι ind oracle
local notation "S" => RelativeHenkinSatisfies U ι hι ind oracle
local notation "N" => relativeModelStructure U ι hι ind oracle hU hA h0

noncomputable def packNames : (n : ℕ) → (Fin n → M) → M
  | 0, _ => 0
  | n+1, a => ppair (a 0) (packNames n (Matrix.vecTail a))

theorem packNames_nth {n : ℕ} (a : Fin n → M) (i : Fin n) :
    (dec (packNames n a)).[((i : ℕ) : M)] = a i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [packNames]
    | succ j => simpa [packNames,Nat.cast_succ,Matrix.vecTail] using ih (Matrix.vecTail a) j

theorem packNames_fvarVec {n : ℕ} (a : Fin n → M) :
    henkinFvarVec (n:M) (packNames n a) = matrixToVec (fun j => (^&(a j) : M)) := by
  apply nth_ext' (n : M) (by simp) (by simp)
  intro i hi
  obtain ⟨j,rfl⟩ := eq_nat_of_lt_nat hi
  have hj : j < n := by exact_mod_cast hi
  rw [nth_henkinFvarVec _ _ _ hi]
  exact (congrArg (fun y : M => (^&y : M)) (packNames_nth a ⟨j,hj⟩)).trans
    (matrixToVec_nth (fun j => (^&(a j) : M)) ⟨j,hj⟩).symm

include hU hA h0 in
theorem relative_packed_old_quote {n : ℕ} (φ : ArithmeticSemisentence n) (a : Fin n → D) :
    S (⌜φ⌝ : M) (n:M) (packNames n (fun i => (a i).val)) ↔
      Semiformula.Evalb (s := (N).lMap inclusion) a φ := by
  let names := fun i : Fin n => (a i).val
  let : Tarski.Structure CutLanguage.L D := N
  have h := relative_quoted_formula_readout U ι hι ind oracle hU hA h0 symbolsStandard
    (Semiformula.lMap inclusion φ) (packNames n names) a (packNames_nth names)
  rw [Semiformula.Evalb,Semiformula.eval_lMap (s₂ := N),quoted_old_closed] at h
  exact h.symm

noncomputable def stepBody (q : Bootstrapping.Semiformula M ℒₒᵣ 3) :
    Bootstrapping.Semiformula M ℒₒᵣ 6 :=
  q.subst ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0,Bootstrapping.Semiterm.bvar 5]

theorem stepBody_val (q : Bootstrapping.Semiformula M ℒₒᵣ 3) :
    (stepBody q).val = subst ℒₒᵣ (childArgs M) q.val := by
  simp [stepBody,childArgs,Matrix.vecHead,Matrix.vecTail,Bootstrapping.Semiterm.bvar]

omit [𝗘𝗤 CutLanguage.L ⪯ U] in
theorem relative_stepBody_reindex (q : Bootstrapping.Semiformula M ℒₒᵣ 3) (z w u v e p : M) :
    S (stepBody q).val 6 (packNames 6 ![z,w,u,v,e,p]) ↔
      S q.val 3 (packNames 3 ![w,z,p]) := by
  let Ls : Bootstrapping.SemitermVec M ℒₒᵣ 6 0 :=
    ![Bootstrapping.Semiterm.fvar z,Bootstrapping.Semiterm.fvar w,Bootstrapping.Semiterm.fvar u,
      Bootstrapping.Semiterm.fvar v,Bootstrapping.Semiterm.fvar e,Bootstrapping.Semiterm.fvar p]
  let Rs : Bootstrapping.SemitermVec M ℒₒᵣ 3 0 :=
    ![Bootstrapping.Semiterm.fvar w,Bootstrapping.Semiterm.fvar z,Bootstrapping.Semiterm.fvar p]
  have hl : henkinFvarVec 6 (packNames 6 ![z,w,u,v,e,p]) =
      matrixToVec (fun i => (Ls i).val) := by
    rw [show (6:M) = (6:ℕ) by simp,packNames_fvarVec]
    rfl
  have hr : henkinFvarVec 3 (packNames 3 ![w,z,p]) =
      matrixToVec (fun i => (Rs i).val) := by
    rw [show (3:M) = (3:ℕ) by simp,packNames_fvarVec]
    rfl
  have hL : IsSemiformula ℒₒᵣ (6:M) (stepBody q).val := by
    simpa only [Nat.cast_ofNat] using (stepBody q).isSemiformula
  have hR : IsSemiformula ℒₒᵣ (3:M) q.val := by
    simpa only [Nat.cast_ofNat] using q.isSemiformula
  unfold RelativeHenkinSatisfies
  rw [old_subst hL (isSemitermVec_henkinFvarVec ℒₒᵣ _ _),
    old_subst hR (isSemitermVec_henkinFvarVec ℒₒᵣ _ _),hl,hr]
  change H ((stepBody q).subst Ls).val ↔ H (q.subst Rs).val
  have he : (stepBody q).subst Ls = q.subst Rs := by
    simp only [stepBody,Bootstrapping.Semiformula.substs_substs]
    congr 1
    apply funext
    simp [Ls,Rs,Fin.forall_fin_succ]
  rw [he]

noncomputable def sigmaRun (a : M) (v e p : D) : Prop :=
  S (sigmaReaderCode a) 3 (packNames 3 ![v.val,e.val,p.val])
noncomputable def piRun (a : M) (v e p : D) : Prop :=
  S (piReaderCode a) 3 (packNames 3 ![v.val,e.val,p.val])

include hU hA h0 in
theorem sigmaRun_succ (a : M) (v e p : D) :
    sigmaRun U ι hι ind oracle (a+1) v e p ↔
      ∃ u w z : D, Semiformula.Evalb (s := (N).lMap inclusion) ![z,w,u,v,e,p] sigmaGuard ∧
        piRun U ι hι ind oracle a w z p := by
  let q : Bootstrapping.Semiformula M ℒₒᵣ 3 := ⟨_,(reader_wellFormed a).2⟩
  let b := (⌜sigmaGuard⌝ : M) ^⋏ (stepBody q).val
  have he : (3:M)+1+1+1 = 6 := by norm_num
  have hG : IsSemiformula CutLanguage.L (6:M) (⌜sigmaGuard⌝ : M) := by
    simpa only [Nat.cast_ofNat] using old_semiformula (Sentence.quote_isSemiformula (V := M) sigmaGuard)
  have hQ : IsSemiformula CutLanguage.L (6:M) (stepBody q).val := by
    simpa only [Nat.cast_ofNat] using old_semiformula (stepBody q).isSemiformula
  have hb : IsSemiformula CutLanguage.L ((3:M)+1+1+1) b := by
    rw [he]
    exact IsSemiformula.and.mpr ⟨hG,hQ⟩
  have hx : IsSemiformula CutLanguage.L ((3:M)+1+1) (^∃ b) := by simp [hb]
  have hy : IsSemiformula CutLanguage.L ((3:M)+1) (^∃ (^∃ b)) := by simp [hx]
  change S (sigmaReaderCode (a+1)) 3 (packNames 3 ![v.val,e.val,p.val]) ↔ _
  rw [sigmaReader_succ,sigmaStep,←stepBody_val q]
  change S (^∃ (^∃ (^∃ b))) 3 _ ↔ _
  rw [relative_satisfies_exists_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hy]
  apply exists_congr
  intro u
  rw [relative_satisfies_exists_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hx]
  apply exists_congr
  intro w
  rw [relative_satisfies_exists_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hb]
  apply exists_congr
  intro z
  rw [he]
  change S b 6 (packNames 6 ![z.val,w.val,u.val,v.val,e.val,p.val]) ↔ _
  rw [show b = (⌜sigmaGuard⌝ : M) ^⋏ (stepBody q).val from rfl,
    relativeHenkinSatisfies_and_iff U ι hι ind oracle hU hA h0 hG hQ,
    relative_stepBody_reindex U ι hι ind oracle q]
  exact and_congr (relative_packed_old_quote U ι hι ind oracle hU hA h0 sigmaGuard ![z,w,u,v,e,p]) Iff.rfl

include hU hA h0 in
theorem piRun_succ (a : M) (v e p : D) :
    piRun U ι hι ind oracle (a+1) v e p ↔
      ∀ u w z : D, Semiformula.Evalb (s := (N).lMap inclusion) ![z,w,u,v,e,p] piGuardNeg ∨
        sigmaRun U ι hι ind oracle a w z p := by
  let q : Bootstrapping.Semiformula M ℒₒᵣ 3 := ⟨_,(reader_wellFormed a).1⟩
  let b := (⌜piGuardNeg⌝ : M) ^⋎ (stepBody q).val
  have he : (3:M)+1+1+1 = 6 := by norm_num
  have hG : IsSemiformula CutLanguage.L (6:M) (⌜piGuardNeg⌝ : M) := by
    simpa only [Nat.cast_ofNat] using old_semiformula (Sentence.quote_isSemiformula (V := M) piGuardNeg)
  have hQ : IsSemiformula CutLanguage.L (6:M) (stepBody q).val := by
    simpa only [Nat.cast_ofNat] using old_semiformula (stepBody q).isSemiformula
  have hb : IsSemiformula CutLanguage.L ((3:M)+1+1+1) b := by
    rw [he]
    exact IsSemiformula.or.mpr ⟨hG,hQ⟩
  have hx : IsSemiformula CutLanguage.L ((3:M)+1+1) (^∀ b) := by simp [hb]
  have hy : IsSemiformula CutLanguage.L ((3:M)+1) (^∀ (^∀ b)) := by simp [hx]
  change S (piReaderCode (a+1)) 3 (packNames 3 ![v.val,e.val,p.val]) ↔ _
  rw [piReader_succ,piStep,←stepBody_val q]
  change S (^∀ (^∀ (^∀ b))) 3 _ ↔ _
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hy]
  apply forall_congr'
  intro u
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hx]
  apply forall_congr'
  intro w
  rw [relative_satisfies_all_on_domain U ι hι ind oracle hU hA h0 symbolsStandard hb]
  apply forall_congr'
  intro z
  rw [he]
  change S b 6 (packNames 6 ![z.val,w.val,u.val,v.val,e.val,p.val]) ↔ _
  rw [show b = (⌜piGuardNeg⌝ : M) ^⋎ (stepBody q).val from rfl,
    relativeHenkinSatisfies_or_iff U ι hι ind oracle hU hA h0 hG hQ,
    relative_stepBody_reindex U ι hι ind oracle q]
  exact or_congr (relative_packed_old_quote U ι hι ind oracle hU hA h0 piGuardNeg ![z,w,u,v,e,p]) Iff.rfl


include hU hA h0 in
theorem sigmaRun_zero (v e p : D) :
    sigmaRun U ι hι ind oracle 0 v e p ↔
      Semiformula.Evalb (s := (N).lMap inclusion) ![v,e,p] baseReader := by
  unfold sigmaRun
  rw [sigmaReader_zero]
  exact relative_packed_old_quote U ι hι ind oracle hU hA h0 baseReader ![v,e,p]

include hU hA h0 in
theorem piRun_zero (v e p : D) :
    piRun U ι hι ind oracle 0 v e p ↔
      Semiformula.Evalb (s := (N).lMap inclusion) ![v,e,p] baseReader := by
  unfold piRun
  rw [piReader_zero]
  exact relative_packed_old_quote U ι hι ind oracle hU hA h0 baseReader ![v,e,p]

end TruthLib.RigidityArithmeticUpper.SatBlock
