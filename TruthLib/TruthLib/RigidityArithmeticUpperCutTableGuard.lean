import TruthLib.RigidityArithmeticUpperCutTableBinary
import TruthLib.RigidityArithmeticUpperSatProofReadLower
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1600
open TruthLib.RigidityFullReflection

/-- The reflection instance has exactly the support and the conclusion code
as its two bound variables. -/
noncomputable def guardedSat (P : Semiformula M ℒₒᵣ 1) : Semiformula M ℒₒᵣ 2 :=
  (supportGuardOpen P).subst (fun _ => Bootstrapping.Semiterm.bvar 0) 🡒
    P.subst (fun _ => Bootstrapping.Semiterm.bvar 1)

theorem guardedSat_closed (P : Semiformula M ℒₒᵣ 1)
    (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val) :
    (ℒₒᵣ).IsSemisentence (2:M) (guardedSat P).val := by
  apply Language.IsSemisentence.imp_iff.mpr
  constructor
  · simpa only [Nat.cast_ofNat] using reindex_no_free_names (supportGuardOpen P)
      (by simpa only [Nat.cast_one] using supportGuardOpen_closed P hP)
      (fun _ : Fin 1 => (0 : Fin 2))
  · simpa only [Nat.cast_ofNat] using reindex_no_free_names P
      (by simpa only [Nat.cast_one] using hP)
      (fun _ : Fin 1 => (1 : Fin 2))

theorem guardedSat_accepted (T : ArithmeticTheory) [T.Δ₁] (a : M) :
    uniformReflectionCode T 2 (guardedSat (satUnary a)).val ∈ (cutBase (fullNext T)).Δ₁Class :=
  binary_nativeRFN_accepted_cutSuccessor T _ (guardedSat_closed _ (satUnary_closed a))

theorem guardedSat_specialize (P : Semiformula M ℒₒᵣ 1) (f p : M) :
    (guardedSat P).subst (m := 0) ![𝕹 f,𝕹 p] = (supportGuard P f 🡒 P.subst ![𝕹 p]) := by
  simp [guardedSat,Semiformula.substs_substs,Matrix.constant_eq_singleton,supportGuardOpen_specialize]

noncomputable def guardedSatGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z g p. ∃ i j v w c r, !qqBvarDef i 0 ∧ !qqBvarDef j 1 ∧
    !adjoinDef v i 0 ∧ !adjoinDef w j 0 ∧
    !(substsGraph ℒₒᵣ) c v g ∧ !(substsGraph ℒₒᵣ) r w p ∧ !qqOrDef z c r”

theorem guardedSatGraph_iff (P : Semiformula M ℒₒᵣ 1) (z : M) :
    guardedSatGraph.val.Eval ![z,(supportGuardNeg P).val,P.val] Empty.elim ↔
      z = (guardedSat P).val := by
  have eq : guardedSat P = ((supportGuardNeg P).subst (fun _ => Bootstrapping.Semiterm.bvar 0) ⋎
      P.subst (fun _ => Bootstrapping.Semiterm.bvar 1)) := by
    simp [guardedSat,supportGuardNeg,Semiformula.imp_def]
  rw [eq]
  simp [guardedSatGraph,Matrix.constant_eq_singleton,Matrix.comp_vecCons'']

theorem guardedSat_proof (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]
    (P : Semiformula M ℒₒᵣ 1) {f p : M}
    (hP : (ℒₒᵣ).IsSemisentence (1:M) P.val)
    (hSent : ∀ q ∈ f, (ℒₒᵣ).IsSentence q)
    (hBack : ∀ q (hq : q ∈ f), T.internalize M ⊢
      P.subst ![𝕹 q] 🡒 (⟨q,(hSent q hq).1⟩ : Semiformula M ℒₒᵣ 0))
    (hp : (ℒₒᵣ).IsSentence p)
    (hFwd : T.internalize M ⊢ (⟨p,hp.1⟩ : Semiformula M ℒₒᵣ 0) 🡒 P.subst ![𝕹 p])
    (h : RelativeProvable T (· ∈ f) p) :
    Provable T (substNumerals (guardedSat P).val ![f,p]) := by
  have hh : T.internalize M ⊢ supportGuard P f 🡒 (⟨p,hp.1⟩ : Semiformula M ℒₒᵣ 0) :=
    tprovable_iff_provable.mpr (native_supportGuard_compact (T:=T) P hP hSent hBack h)
  have hv : T.internalize M ⊢ (guardedSat P).subst (m:=0) ![𝕹 f,𝕹 p] := by
    rw [guardedSat_specialize]
    exact Entailment.C_trans hh hFwd
  simpa [substNumerals,Semiformula.val_substs,Matrix.constant_eq_singleton,
    Matrix.vecHead,Matrix.vecTail,Bootstrapping.Arithmetic.val_numeral] using (tprovable_iff_provable.mp hv)

open InternalPrefix.Merge.Normalize

theorem guardedSat_proof_of_scope (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]
    (hT : ∀ p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class (V := M), p ∈ T.Δ₁Class)
    {a f p : M} (hp : (ℒₒᵣ).IsSentence p) (hr : SigmaPullback a 0 p)
    (hSent : ∀ q ∈ f, (ℒₒᵣ).IsSentence q ∧ SigmaPullback a 0 q)
    (h : RelativeProvable T (· ∈ f) p) :
    Provable T (substNumerals (guardedSat (satUnary a)).val ![f,p]) := by
  apply guardedSat_proof T _ (satUnary_closed a) (fun q hq => (hSent q hq).1)
    (fun q hq => tprovable_satUnary_reverse T hT (hSent q hq).1 (hSent q hq).2) hp _ h
  have hg := tprovable_satUnary_all_sentences T hT hp hr.2
  generalize ((satUnary a).subst (m:=0) ![𝕹 p]) = Q at hg ⊢
  generalize (⟨p,hp.isSemiformula⟩ : Formula M ℒₒᵣ) = A at hg ⊢
  cl_prover [hg]

end TruthLib.RigidityArithmeticUpper.CutLanguage
