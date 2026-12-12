import TruthLib.RigidityArithmeticUpperSupportGuardStageRFN
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000
set_option maxRecDepth 1600

noncomputable def rfnGuardTwoTemplate : ArithmeticSemisentence 4 :=
  “p s x z. !(ssnums (k := 2)).val s p x z”

noncomputable def rfnGuardTwo (q : M) : Bootstrapping.Semiformula M ℒₒᵣ 3 :=
  (⌜rfnGuardTwoTemplate⌝ : Bootstrapping.Semiformula M ℒₒᵣ 4).subst
    (Fin.cases (𝕹 q) (fun i => Bootstrapping.Semiterm.bvar i))

noncomputable def rfnProvTwo (T : ArithmeticTheory) [T.Δ₁] : Bootstrapping.Semiformula M ℒₒᵣ 3 :=
  (⌜(provable T).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 1).subst
    (fun _ => Bootstrapping.Semiterm.bvar 0)

noncomputable def rfnBodyTwo (P : Bootstrapping.Semiformula M ℒₒᵣ 2) :
    Bootstrapping.Semiformula M ℒₒᵣ 3 :=
  P.subst (fun i => Bootstrapping.Semiterm.bvar i.succ)

private theorem bvarVec_two_eq : bvarVec (1:M) (2:M) = ?[^#1,^#2] := by
  rw [show (2:M) = (2:ℕ) by simp,bvarVec_eq_matrixToVec]
  simp [matrixToVec_succ,Matrix.vecHead,Matrix.vecTail,one_add_one_eq_two]

theorem rfnGuardTwo_val (q : M) :
    (rfnGuardTwo q).val =
      subst ℒₒᵣ (^#0 ∷ numeral q ∷ bvarVec 1 (2:M)) (ssnumsCode 2) := by
  have e : (⌜rfnGuardTwoTemplate⌝ : Bootstrapping.Semiformula M ℒₒᵣ 4) =
      (⌜(ssnums (k := 2)).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 4).subst
        ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0,
          Bootstrapping.Semiterm.bvar 2,Bootstrapping.Semiterm.bvar 3] := by
    rw [rfnGuardTwoTemplate,typed_quote_rew_subst]
    rfl
  rw [rfnGuardTwo,e,Bootstrapping.Semiformula.substs_substs]
  let w : Bootstrapping.SemitermVec M ℒₒᵣ 4 3 :=
    Fin.cases (𝕹 q) (fun i : Fin 3 => Bootstrapping.Semiterm.bvar i)
  let z : Bootstrapping.SemitermVec M ℒₒᵣ 4 4 :=
    ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 0,
      Bootstrapping.Semiterm.bvar 2,Bootstrapping.Semiterm.bvar 3]
  let z' : Bootstrapping.SemitermVec M ℒₒᵣ 4 3 :=
    ![Bootstrapping.Semiterm.bvar 0,𝕹 q,Bootstrapping.Semiterm.bvar 1,
      Bootstrapping.Semiterm.bvar 2]
  have H : (fun i : Fin 4 => (z i).subst w) = z' := by
    apply funext
    simp only [Fin.forall_fin_succ,z,z',Matrix.cons_val_zero,Matrix.cons_val_succ,
      Bootstrapping.Semiterm.substs_bvar]
    exact ⟨rfl,rfl,rfl,rfl,fun i => Fin.elim0 i⟩
  change ((⌜(ssnums (k := 2)).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 4).subst
    (fun i => (z i).subst w)).val = _
  rw [H,bvarVec_two_eq,show (2:M) = (2:ℕ) by simp,ssnumsCode_quote]
  simp only [z',Bootstrapping.Semiformula.val_substs,Bootstrapping.SemitermVec.val_cons,
    Bootstrapping.SemitermVec.val_nil,Bootstrapping.Semiterm.bvar_val,Bootstrapping.Arithmetic.val_numeral,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Sentence.quote_eq]
  norm_num

theorem rfnProvTwo_val (T : ArithmeticTheory) [T.Δ₁] :
    (rfnProvTwo (M := M) T).val = subst ℒₒᵣ ?[^#0] ⌜T.standardProvability.prov⌝ := by
  simp [rfnProvTwo,Sentence.quote_eq,Matrix.constant_eq_singleton,Matrix.vecHead,Matrix.vecTail,
    Bootstrapping.Semiterm.bvar]

theorem rfnBodyTwo_val (P : Bootstrapping.Semiformula M ℒₒᵣ 2) :
    (rfnBodyTwo P).val = subst ℒₒᵣ (bvarVec 1 (2:M)) P.val := by
  have e : (fun i : Fin 2 => (Bootstrapping.Semiterm.bvar i.succ :
      Bootstrapping.Semiterm M ℒₒᵣ 3)) =
      ![Bootstrapping.Semiterm.bvar 1,Bootstrapping.Semiterm.bvar 2] := by
    apply funext
    simp only [Fin.forall_fin_succ]
    exact ⟨rfl,rfl,fun i => Fin.elim0 i⟩
  simp [rfnBodyTwo,e,Bootstrapping.Semiterm.bvar_val,bvarVec_two_eq]

theorem rfn_two_native_code (T : ArithmeticTheory) [T.Δ₁] (P : Bootstrapping.Semiformula M ℒₒᵣ 2) :
    uniformReflectionCode T 2 P.val =
      ^∀ (^∀ (^∀ (imp ℒₒᵣ (rfnGuardTwo P.val).val (imp ℒₒᵣ (rfnProvTwo T).val (rfnBodyTwo P).val)))) := by
  rw [rfnGuardTwo_val,rfnProvTwo_val,rfnBodyTwo_val,uniformReflectionCode]
  let B := imp ℒₒᵣ (subst ℒₒᵣ (^#0 ∷ numeral P.val ∷ bvarVec 1 (2:M)) (ssnumsCode 2))
    (imp ℒₒᵣ (subst ℒₒᵣ ?[^#0] ⌜T.standardProvability.prov⌝) (subst ℒₒᵣ (bvarVec 1 (2:M)) P.val))
  change qqAlls (^∀ B) (2:M) = ^∀ (^∀ (^∀ B))
  conv_lhs => arg 2; rw [show (2:M) = 0+1+1 by norm_num]
  simp only [qqAlls_succ',qqAlls_zero]

open TruthLib.RigidityFullReflection
set_option maxHeartbeats 1600000 in
theorem binary_nativeRFN_sentence (T : ArithmeticTheory) [T.Δ₁]
    (P : Semiformula M ℒₒᵣ 2) (hP : (ℒₒᵣ).IsSemisentence (2:M) P.val) :
    (ℒₒᵣ).IsSentence (uniformReflectionCode T 2 P.val) := by
  have hg : (ℒₒᵣ).IsSemisentence (3:M) (rfnGuardTwo P.val).val := by
    simpa only [Nat.cast_ofNat,rfnGuardTwo,id] using numeral_reindex_no_free_names
      (⌜rfnGuardTwoTemplate⌝ : Semiformula M ℒₒᵣ 4)
      (Language.IsSemisentence.quote (V:=M) rfnGuardTwoTemplate) P.val (id : Fin 3 → Fin 3)
  have hp : (ℒₒᵣ).IsSemisentence (3:M) (rfnProvTwo (M:=M) T).val := by
    simpa only [Nat.cast_ofNat,rfnProvTwo] using reindex_no_free_names
      (⌜(provable T).val⌝ : Semiformula M ℒₒᵣ 1)
      (Language.IsSemisentence.quote (V:=M) (provable T).val) (fun _ : Fin 1 => (0 : Fin 3))
  have hb : (ℒₒᵣ).IsSemisentence (3:M) (rfnBodyTwo P).val := by
    simpa only [Nat.cast_ofNat,rfnBodyTwo, show ((2+1:ℕ):M) = 3 by norm_num] using reindex_no_free_names P
      (by simpa only [Nat.cast_ofNat] using hP) (Fin.succ : Fin 2 → Fin 3)
  rw [rfn_two_native_code]
  change (ℒₒᵣ).IsSemisentence (0:M) _
  apply Language.IsSemisentence.all_iff.mpr
  rw [zero_add]
  apply Language.IsSemisentence.all_iff.mpr
  rw [one_add_one_eq_two]
  apply Language.IsSemisentence.all_iff.mpr
  rw [show (2:M)+1=3 by norm_num]
  exact Language.IsSemisentence.imp_iff.mpr ⟨hg, Language.IsSemisentence.imp_iff.mpr ⟨hp,hb⟩⟩

theorem binary_nativeRFN_accepted_cutSuccessor (T : ArithmeticTheory) [T.Δ₁]
    (P : Semiformula M ℒₒᵣ 2) (hP : (ℒₒᵣ).IsSemisentence (2:M) P.val) :
    uniformReflectionCode T 2 P.val ∈ (cutBase (fullNext T)).Δ₁Class := by
  change uniformReflectionCode T 2 P.val ∈ ((cutLift (fullNext T)) ∪ 𝗘𝗤 L).Δ₁Class
  apply Theory.Δ₁Class.mem_union.mpr
  apply Or.inl
  apply (cutLift_mem_iff (fullNext T)).mpr
  exact ⟨(fullNextClass_exact T _).mpr (Or.inr (nativeFullReflection_all T 2 P.val hP)),
    old_sentence (binary_nativeRFN_sentence T P hP)⟩

end TruthLib.RigidityArithmeticUpper.CutLanguage
