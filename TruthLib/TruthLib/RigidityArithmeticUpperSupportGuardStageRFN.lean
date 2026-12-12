import TruthLib.RigidityCompactReflectionStages
import TruthLib.RigidityArithmeticUpperCutNumeration
import TruthLib.RigidityArithmeticUpperSatNativeCodeTransport
import TruthLib.RigidityArithmeticUpperSupportGuardReflection

namespace TruthLib.RigidityArithmeticUpper
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic TruthLib.RigidityFullReflection SatBlock CutLanguage
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

set_option maxHeartbeats 1600000 in
theorem unary_nativeRFN_sentence (T : ArithmeticTheory) [T.Δ₁]
    (P : Semiformula M ℒₒᵣ 1) (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    (ℒₒᵣ).IsSentence (uniformReflectionCode T 1 P.val) := by
  have hg : (ℒₒᵣ).IsSemisentence (2:M) (rfnGuardOne P.val).val := by
    simpa only [Nat.cast_ofNat,rfnGuardOne,id] using numeral_reindex_no_free_names
      (⌜rfnGuardOneTemplate⌝ : Semiformula M ℒₒᵣ 3)
      (Language.IsSemisentence.quote (V:=M) rfnGuardOneTemplate) P.val (id : Fin 2 → Fin 2)
  have hp : (ℒₒᵣ).IsSemisentence (2:M) (rfnProvOne (M:=M) T).val := by
    simpa only [Nat.cast_ofNat,rfnProvOne] using reindex_no_free_names
      (⌜(provable T).val⌝ : Semiformula M ℒₒᵣ 1)
      (Language.IsSemisentence.quote (V:=M) (provable T).val) (fun _ : Fin 1 => (0 : Fin 2))
  have hb : (ℒₒᵣ).IsSemisentence (2:M) (rfnBodyOne P).val := by
    simpa only [Nat.cast_ofNat,rfnBodyOne] using reindex_no_free_names P
      (by simpa only [Nat.cast_one] using hP) (fun _ : Fin 1 => (1 : Fin 2))
  rw [rfn_one_native_code]
  change (ℒₒᵣ).IsSemisentence (0:M) _
  apply Language.IsSemisentence.all_iff.mpr
  rw [zero_add]
  apply Language.IsSemisentence.all_iff.mpr
  rw [one_add_one_eq_two]
  exact Language.IsSemisentence.imp_iff.mpr ⟨hg, Language.IsSemisentence.imp_iff.mpr ⟨hp,hb⟩⟩

theorem unary_nativeRFN_accepted_cutSuccessor (T : ArithmeticTheory) [T.Δ₁]
    (P : Semiformula M ℒₒᵣ 1) (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    uniformReflectionCode T 1 P.val ∈ (cutBase (fullNext T)).Δ₁Class := by
  change uniformReflectionCode T 1 P.val ∈ ((cutLift (fullNext T)) ∪ 𝗘𝗤 L).Δ₁Class
  apply Theory.Δ₁Class.mem_union.mpr
  apply Or.inl
  apply (cutLift_mem_iff (fullNext T)).mpr
  exact ⟨(fullNextClass_exact T _).mpr (Or.inr (nativeFullReflection_all T 1 P.val hP)),
    old_sentence (unary_nativeRFN_sentence T P hP)⟩

theorem signedSupportGuard_closed_unary (P : Semiformula M ℒₒᵣ 1)
    (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    (ℒₒᵣ).IsSemisentence (1:M) (supportGuardNeg P).val := by
  exact Language.IsSemisentence.neg_iff.mpr (supportGuardOpen_closed P hP)

theorem negSupportGuard_nativeRFN_accepted_cutSuccessor (T : ArithmeticTheory) [T.Δ₁]
    (P : Semiformula M ℒₒᵣ 1) (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    uniformReflectionCode T 1 (supportGuardNeg P).val ∈ (cutBase (fullNext T)).Δ₁Class := by
  exact unary_nativeRFN_accepted_cutSuccessor T _ (signedSupportGuard_closed_unary P hP)

theorem satNegSupportGuard_nativeRFN_accepted_cutSuccessor (T : ArithmeticTheory) [T.Δ₁]
    (a : M) :
    uniformReflectionCode T 1 (supportGuardNeg (satUnary a)).val ∈
      (cutBase (fullNext T)).Δ₁Class :=
  negSupportGuard_nativeRFN_accepted_cutSuccessor T (satUnary a) (satUnary_closed a)

end TruthLib.RigidityArithmeticUpper
