import TruthLib.RigidityArithmeticUpperSatProofHomogeneousFront
import TruthLib.RigidityArithmeticUpperSatProofStageOne

/-! Exact literal Sat₁ object proof for an already homogeneous
positive quantifier block. This passes through the actual front-end
and reader codes. The block length is arbitrary in M; the test does
not cover nonstandard block rank or general normalizer proof codes. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 700000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def satOneStandard : ArithmeticSemisentence 2 :=
  “p e. ∃ v m, !frontGraph.val 1 v m p e ∧ !oneSigmaReaderTemplate v e m”

private noncomputable def satOneFront : ArithmeticSemisentence 4 := frontGraph.val/[‘1’,#1,#0,#2,#3]
private noncomputable def satOneBack : ArithmeticSemisentence 4 := oneSigmaReaderTemplate/[#1,#3,#0]

private theorem satOneFront_quote :
    (⌜satOneFront⌝ : M) = subst ℒₒᵣ (frontArgs 1) (⌜frontGraph.val⌝ : M) := by
  have h1 : (⌜(‘1’ : ClosedSemiterm ℒₒᵣ 4)⌝ : M) = numeral 1 := by
    rw [Semiterm.empty_quote_eq]
    simpa only [Nat.cast_one,Bootstrapping.Arithmetic.val_numeral] using congrArg (fun t : Bootstrapping.Semiterm M ℒₒᵣ 4 => t.val)
      (Semiterm.empty_typed_quote_numeral_eq_numeral (V := M) (n := 4) 1)
  rw [satOneFront,Semisentence.quote_substs]
  simp only [matrixToVec_succ,matrixToVec_nil,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Function.comp_apply,Semiterm.empty_quote_bvar,h1,Fin.val_zero,Fin.val_one,
    Nat.cast_zero,Nat.cast_one,frontArgs]
  rfl

private theorem satOneBack_quote :
    (⌜satOneBack⌝ : M) = subst ℒₒᵣ (readerArgs M) (sigmaReaderCode 1) := by
  rw [satOneBack,Semisentence.quote_substs,←oneSigmaReaderTemplate_code]
  simp only [matrixToVec_succ,matrixToVec_nil,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Function.comp_apply,Semiterm.empty_quote_bvar,Fin.val_zero,Fin.val_one,Nat.cast_zero,
    Nat.cast_one,readerArgs]
  rfl

theorem satCode_one_quote : satCode (1:M) = (⌜satOneStandard⌝ : M) := by
  change satCode (1:M) = ⌜(∃¹ ∃¹ (satOneFront ⋏ satOneBack))⌝
  rw [Sentence.quote_ex,Sentence.quote_ex,Sentence.quote_and,satOneFront_quote,satOneBack_quote,satCode]

private noncomputable def nativeFrontCompare (G : 𝚺ᴬ₁.Semisentence 5)
    (S : ArithmeticSemisentence 2) (R : ArithmeticSemisentence 3) : ArithmeticSemisentence 3 :=
  “v m p. !G.val 1 v m p 0 → (!S p 0 ↔ !R v 0 m)”

noncomputable def satOneCompare : ArithmeticSemisentence 3 :=
  nativeFrontCompare frontGraph satOneStandard oneSigmaReaderTemplate

theorem eval_satOneCompare (v m p : M) : M ⊧/![v,m,p] satOneCompare := by
  have h : (M ⊧/![(1:M),v,m,p,0] frontGraph.val) →
      ((M ⊧/![p,0] satOneStandard) ↔ (M ⊧/![v,0,m] oneSigmaReaderTemplate)) := by
    intro hf
    have h := (frontGraph_iff (1:M) v m p 0).mp hf
    rcases h with ⟨hp,rfl,rfl⟩
    simp only [len_nil] at hp
    simp [satOneStandard,frontGraph_iff,hp,Matrix.comp_vecCons'']
  simpa [satOneCompare,nativeFrontCompare,LogicalConnective.Prop.arrow_eq,LogicalConnective.Prop.iff_eq,
    Matrix.comp_vecCons''] using h

private noncomputable def nativeFrontGuard (G : 𝚺ᴬ₁.Semisentence 5) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “v m p. !G 1 v m p 0”

private theorem tprovable_nativeFrontCompare (G : 𝚺ᴬ₁.Semisentence 5)
    (S : ArithmeticSemisentence 2) (R : ArithmeticSemisentence 3)
    (hSem : ∀ (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : Fin 3 → W),
      W ⊧/e (nativeFrontCompare G S R))
    (v m p : M) (hf : M ⊧/![(1:M),v,m,p,0] G.val) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⌜S⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 p,𝕹 0] 🡘
      (⌜R⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst ![𝕹 v,𝕹 0,𝕹 m] := by
  have h := tprovable_subst_of_PA_models (F := nativeFrontCompare G S R) hSem
    (![𝕹 v,𝕹 m,𝕹 p] : Bootstrapping.SemitermVec M ℒₒᵣ 3 0)
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⌜(nativeFrontGuard G).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst ![𝕹 v,𝕹 m,𝕹 p] 🡒
      ((⌜S⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 p,𝕹 0] 🡘
       (⌜R⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst ![𝕹 v,𝕹 0,𝕹 m]) := by
    simpa [nativeFrontCompare,nativeFrontGuard,typed_quote_rew_subst,
      Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail] using h
  have g := tprovable_subst_numeral_of_sigma1 (T := (𝗣𝗔 : ArithmeticTheory)) (nativeFrontGuard G)
    (w := ![v,m,p]) (by simpa [nativeFrontGuard,Matrix.comp_vecCons''] using hf)
  apply h' ⨀ ?_
  have hv : (fun i : Fin 3 => (𝕹 (![v,m,p] i) : Term M ℒₒᵣ)) = ![𝕹 v,𝕹 m,𝕹 p] := by
    apply funext
    simp [Fin.forall_fin_succ]
  rwa [hv] at g

private theorem satSemiformula_one_typed :
    satSemiformula (1:M) = (⌜satOneStandard⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2) := by
  apply Bootstrapping.Semiformula.ext
  exact satCode_one_quote

theorem tprovable_satOne_compared (v m p : M)
    (hf : M ⊧/![(1:M),v,m,p,0] frontGraph.val) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ satClosedInstance 1 p 🡘 oneSigmaReaderNative v m := by
  rw [satClosedInstance,satSemiformula_one_typed,oneSigmaReaderNative]
  apply tprovable_nativeFrontCompare frontGraph satOneStandard oneSigmaReaderTemplate ?_ v m p hf
  intro W _ _ e
  have he : (![e 0,e 1,e 2] : Fin 3 → W) = e := by
    apply funext
    simp [Fin.forall_fin_succ]
  exact (congrArg (fun x : Fin 3 → W => W ⊧/x satOneCompare) he).mp
    (eval_satOneCompare (e 0) (e 1) (e 2))

theorem provable_satOne_homogeneous_biconditional {k p : M}
    (hp : (ℒₒᵣ).IsSemisentence k p) (hb : IsBounded p)
    (hU : ∀ j≤k, j≠0 → ¬ IsBounded (qqExss p j)) :
    Provable (𝗣𝗔 : ArithmeticTheory)
      (iff ℒₒᵣ (qqExss p k) (satClosedInstance 1 (qqExss p k)).val) := by
  let P : Formula M ℒₒᵣ := ⟨qqExss p k, IsSemiformula.qqExss (by simpa using hp.isSemiformula)⟩
  let V := repeatVec (0:M) k
  have hp' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡘 oneSigmaReaderNative V p := by
    apply tprovable_iff_provable.mpr
    rw [Bootstrapping.Semiformula.val_iff,oneSigmaReaderNative_val]
    exact provable_homogeneous_exists_iff_literal_reader hp hb (run_repeat_zero k).symm (by simp [V])
  have hs := tprovable_satOne_compared V p (qqExss p k)
    (frontGraph_homogeneous_exists hp.isSemiformula hb hU)
  have h : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡘 satClosedInstance 1 (qqExss p k) := by
    generalize satClosedInstance (1:M) (qqExss p k) = S at hs ⊢
    generalize oneSigmaReaderNative V p = Q at hp' hs
    generalize P = R at hp' ⊢
    cl_prover [hp',hs]
  exact tprovable_iff_provable.mp h

end TruthLib.RigidityArithmeticUpper.SatBlock
