import TruthLib.RigidityArithmeticUpperSatProofReaderShell

/-! Actual transition uniqueness when the current block is empty, in both polarities. Propagates the raw environment term, even in the presence of ambient free names. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 550000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def emptyRunTest (d : Bool) : 𝚺ᴬ₁.Semisentence 1 :=
  if d then .mkSigma “v. !runGraph 0 0 v” else .mkSigma “v. !runGraph 0 1 v”

theorem emptyRunTest_iff (d : Bool) (v : M) :
    (M ⊧/![v] (emptyRunTest d).val) ↔ run (polarityBit d) v = 0 := by
  cases d <;> simp [emptyRunTest,polarityBit,runGraph_iff,Matrix.comp_vecCons'',eq_comm]

private noncomputable def emptyRunLaw (d : Bool) : ArithmeticSemisentence 6 :=
  “z w u v e m. !(emptyRunTest d).val v →
    (!(polarityGuard d) z w u v e m ↔ z = e ∧ (w = v ∧ (u = 0 ∧ ⊤)))”

private theorem eval_emptyRunLaw (d : Bool) (s : Fin 6 → M) : M ⊧/s (emptyRunLaw d) := by
  have h (z w u v e : M) (hr : run (polarityBit d) v = 0) :
      Transition (polarityBit d) v e u w z ↔ z=e ∧ w=v ∧ u=0 := by
    by_cases hu : u=0
    · simp [Transition,hr,hu,and_comm]
    · simp [Transition,hr,len_zero_iff_eq_nil,hu]
  simpa [emptyRunLaw,LogicalConnective.Prop.arrow_eq,LogicalConnective.Prop.iff_eq,
    emptyRunTest_iff,polarityGuard_iff,Matrix.comp_vecCons''] using h (s 0) (s 1) (s 2) (s 3) (s 4)

theorem tprovable_emptyRun_guard {v : M} (d : Bool) (m : M) (e z w u : Term M ℒₒᵣ)
    (hr : run (polarityBit d) v = 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ shellGuardAt d v m e z w u 🡘
      ((z ≐ e) ⋏ ((w ≐ 𝕹 v) ⋏ ((u ≐ 𝕹 0) ⋏ ⊤))) := by
  have h := tprovable_subst_of_PA_models (F:=emptyRunLaw d)
    (fun _ _ _ s => eval_emptyRunLaw d s) (![z,w,u,𝕹 v,e,𝕹 m] :
      Bootstrapping.SemitermVec M ℒₒᵣ 6 0)
  have g := tprovable_subst_numeral_of_sigma1 (T:=(𝗣𝗔 : ArithmeticTheory)) (emptyRunTest d)
    (w:=![v]) ((emptyRunTest_iff d v).mpr hr)
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⌜(emptyRunTest d).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 1).subst ![𝕹 v] 🡒
      (shellGuardAt d v m e z w u 🡘 ((z ≐ e) ⋏ ((w ≐ 𝕹 v) ⋏ ((u ≐ 𝕹 0) ⋏ ⊤)))) := by
    simpa [emptyRunLaw,shellGuardAt,typed_quote_rew_subst,Bootstrapping.Semiformula.substs_substs,
      Matrix.vecHead,Matrix.vecTail,equal_eq_equals,Matrix.constant_eq_singleton] using h
  apply h' ⨀ ?_
  simpa [Matrix.constant_eq_singleton] using g

theorem tprovable_emptyRun_guard_ground {v : M} (d : Bool) (m : M) (e : Term M ℒₒᵣ)
    (hr : run (polarityBit d) v = 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ shellGuardAt d v m e e (𝕹 v) (𝕹 0) := by
  apply K_right (tprovable_emptyRun_guard d m e e (𝕹 v) (𝕹 0) hr) ⨀ ?_
  exact K_intro (tprovable_equal_refl _ _) (K_intro (tprovable_equal_refl _ _) (K_intro (tprovable_equal_refl _ _) (by simp)))

theorem tprovable_emptyRun_guard_free {v : M} (d : Bool) (m : M) (e : Term M ℒₒᵣ)
    (hr : run (polarityBit d) v = 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      ((Bootstrapping.Semiformula.shift^[3] (shellFrame ⌜polarityGuard d⌝ v m e)).subst (nativeFreshNames 3)) 🡒
        pointEqualities 3 (nativeFreshNames 3) (Bootstrapping.Semiterm.shift^[3] ⨟ ![e,𝕹 v,𝕹 0]) := by
  let z := nativeFreshNames (M:=M) 3
  have hz : nativeFreshNames (M:=M) 3 = ![z 0,z 1,z 2] := by
    apply funext
    simp [Fin.forall_fin_succ,z]
  have h := K_left (tprovable_emptyRun_guard d m e.shift.shift.shift (z 0) (z 1) (z 2) hr)
  rw [hz,Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',
    Function.iterate_zero_apply,shellFrame_shift,typed_quote_shift,shellFrame_shift,typed_quote_shift,
    shellFrame_shift,typed_quote_shift,shellFrame_guardAt]
  simpa [pointEqualities,Function.iterate_succ_apply',Matrix.vecHead,Matrix.vecTail] using h

end TruthLib.RigidityArithmeticUpper.SatBlock
