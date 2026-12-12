import TruthLib.RigidityArithmeticUpperSatInductionReindex
import TruthLib.RigidityArithmeticUpperSatCSInherit
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.InternalTSchema

/-! A genuine proof-code base case for literal Sat: all internally
coded bounded arithmetic sentences, not a standard-depth bound.
The output is an accepted PA derivation of the biconditional with
the actual literal Sat₀ code instance, not semantic equivalence. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Literal instantiation of the compiler's two free slots. -/
noncomputable def satClosedInstance (a p : M) : Formula M ℒₒᵣ :=
  (satSemiformula a).subst ![𝕹 p,𝕹 0]

theorem satClosedInstance_closed (a p : M) :
    (ℒₒᵣ).IsSentence (satClosedInstance a p).val := by
  have h := subst_no_free_names (satSemiformula a) (satCode_closed a)
    (![𝕹 p,𝕹 0] : Bootstrapping.SemitermVec M ℒₒᵣ 2 0) (by
      intro i
      cases i using Fin.cases with
      | zero => ext; simp [Bootstrapping.Semiterm.shift,numeral_shift]
      | succ j =>
        have e : j = 0 := Subsingleton.elim _ _
        subst j
        ext
        change termShift ℒₒᵣ (numeral (0:M)) = numeral 0
        exact numeral_shift 0)
  simpa only [satClosedInstance,Nat.cast_zero] using h

noncomputable def satZeroStandard : ArithmeticSemisentence 2 :=
  “p e. ∃ v m, !frontGraph.val 0 v m p e ∧ !baseReader v e m”

private noncomputable def satZeroFront : ArithmeticSemisentence 4 := frontGraph.val/[‘0’,#1,#0,#2,#3]
private noncomputable def satZeroBack : ArithmeticSemisentence 4 := baseReader/[#1,#3,#0]

private theorem satZeroFront_quote :
    (⌜satZeroFront⌝ : M) = subst ℒₒᵣ (frontArgs 0) (⌜frontGraph.val⌝ : M) := by
  have h0 : (⌜(‘0’ : ClosedSemiterm ℒₒᵣ 4)⌝ : M) = numeral 0 := by
    rw [Semiterm.empty_quote_eq]
    exact congrArg (fun t : Bootstrapping.Semiterm M ℒₒᵣ 4 => t.val)
      (Semiterm.empty_typed_quote_numeral_eq_numeral (V := M) (n := 4) 0)
  rw [satZeroFront,Semisentence.quote_substs]
  simp only [matrixToVec_succ,matrixToVec_nil,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Function.comp_apply,Semiterm.empty_quote_bvar,h0,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,frontArgs]
  rfl

private theorem satZeroBack_quote :
    (⌜satZeroBack⌝ : M) = subst ℒₒᵣ (readerArgs M) (⌜baseReader⌝ : M) := by
  rw [satZeroBack,Semisentence.quote_substs]
  simp only [matrixToVec_succ,matrixToVec_nil,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Function.comp_apply,Semiterm.empty_quote_bvar,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,readerArgs]
  rfl

theorem satCode_zero_quote : satCode (0:M) = (⌜satZeroStandard⌝ : M) := by
  change satCode (0:M) = ⌜(∃¹ ∃¹ (satZeroFront ⋏ satZeroBack))⌝
  rw [Sentence.quote_ex,Sentence.quote_ex,Sentence.quote_and,satZeroFront_quote,satZeroBack_quote]
  rw [satCode,sigmaReader_zero]

theorem eval_satZero_bounded (p : M) (hp : IsSemiformula ℒₒᵣ (0:M) p) (hb : IsBounded p) :
    (M ⊧/![p,0] satZeroStandard) ↔ BoundedSatisfied 0 p := by
  have hσ : SigmaPullback (0:M) 0 p := sigmaPullback_bounded hp hb
  have hc : compile (0:M) p = leaf p := compile_bounded hp hb
  simp [satZeroStandard,frontGraph_iff,eval_baseReader,hσ,hc,leaf,Semiformula.Evalb,
    Matrix.comp_vecCons'']

noncomputable def satZeroGuard : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. !(isSemisentence ℒₒᵣ).sigma 0 p ∧ !isBounded.sigma p”

theorem satZeroGuard_iff (p : M) :
    (M ⊧/![p] satZeroGuard.val) ↔ (ℒₒᵣ).IsSentence p ∧ IsBounded p := by
  simp [satZeroGuard]

noncomputable def satZeroCompare : ArithmeticSemisentence 1 :=
  satZeroGuard.val 🡒 ((satZeroStandard/[#0,‘0’]) 🡘 (psatDef.val/[‘0’,#0]))

theorem eval_satZeroCompare (p : M) : M ⊧/![p] satZeroCompare := by
  have h₂ := eval_psatDef (![0,p] : Fin 2 → M)
  have h (hg : M ⊧/![p] satZeroGuard.val) :
      (M ⊧/![p,0] satZeroStandard) ↔ (M ⊧/![0,p] psatDef.val) := by
    obtain ⟨hp,hb⟩ := (satZeroGuard_iff p).mp hg
    exact (eval_satZero_bounded p hp.isSemiformula hb).trans (by simpa using h₂.symm)
  simpa [satZeroCompare,LogicalConnective.Prop.arrow_eq,Semiformula.eval_substs,Semiformula.Evalb,
    Arithmetic.numeral_eq_natCast_app] using h

theorem tprovable_sat_zero_compare (p : M) (hp : (ℒₒᵣ).IsSentence p) (hb : IsBounded p) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ satClosedInstance 0 p 🡘
      (⌜psatDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 0,𝕹 p] := by
  have hStd : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀¹ satZeroCompare) := by
    apply complete.{0} 𝗣𝗔
    intro W _ _
    simpa [models_iff,Semiformula.Evalb] using fun x : W => eval_satZeroCompare x
  have hTot : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      ∀¹ (⌜satZeroCompare⌝ : Bootstrapping.Semiformula M ℒₒᵣ 1) := by
    simpa only [LCWQIsoGödelQuote.all] using
      (tprovable_tquote_iff_provable_quote_sentence.mpr (internalize_provability hStd) :
        (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (⌜(∀¹ satZeroCompare)⌝ : Formula M ℒₒᵣ))
  have h := TProof.specialize! hTot (𝕹 p : Term M ℒₒᵣ)
  have hg := tprovable_subst_numeral_of_sigma1 (T := (𝗣𝗔 : ArithmeticTheory)) satZeroGuard
    (w := ![p]) ((satZeroGuard_iff p).mpr ⟨hp,hb⟩)
  have e : satSemiformula (0:M) =
      (⌜satZeroStandard⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2) := by
    apply Bootstrapping.Semiformula.ext
    simpa [satSemiformula_val,Sentence.quote_eq] using (satCode_zero_quote (M := M))
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      ((⌜satZeroGuard.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 1).subst ![𝕹 p]) 🡒
      (satClosedInstance 0 p 🡘 (⌜psatDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 0,𝕹 p]) := by
    simpa [satZeroCompare,satClosedInstance,e,typed_quote_rew_subst,Bootstrapping.Semiformula.substs_substs,
      Matrix.vecHead,Matrix.vecTail] using h
  apply h' ⨀ ?_
  simpa [Matrix.constant_eq_singleton] using hg

theorem tprovable_sat_zero_bounded_biconditional {p : M} (hp : (ℒₒᵣ).IsSentence p) (hb : IsBounded p) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⟨p,hp.isSemiformula⟩ : Formula M ℒₒᵣ) 🡘 satClosedInstance 0 p := by
  let P : Formula M ℒₒᵣ := ⟨p,hp.isSemiformula⟩
  have h₁ := (tprovable_instFormula_iff (T := (𝗣𝗔 : ArithmeticTheory)) hp.isSemiformula).mpr <|
    provable_iff_psat_of_isBounded p p hb 0 (by simp) (by simp) hp
  have e : instFormula 0 p hp.isSemiformula = P := by
    apply Bootstrapping.Semiformula.ext
    exact subst_eq_self_of_le hp.isSemiformula (by simp) le_rfl (by simp)
  rw [e,assignment_zero] at h₁
  change (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
    P 🡘 (⌜psatDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 0,𝕹 p] at h₁
  have h₂ := tprovable_sat_zero_compare p hp hb
  generalize (⌜psatDef.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 0,𝕹 p] = X at h₁ h₂
  generalize satClosedInstance (0:M) p = Y at h₂ ⊢
  cl_prover [h₁,h₂]

theorem provable_sat_zero_bounded_biconditional {p : M} (hp : (ℒₒᵣ).IsSentence p) (hb : IsBounded p) :
    Provable (𝗣𝗔 : ArithmeticTheory) (Bootstrapping.iff ℒₒᵣ p (satClosedInstance 0 p).val) :=
  tprovable_iff_provable.mp (tprovable_sat_zero_bounded_biconditional hp hb)

end TruthLib.RigidityArithmeticUpper.SatBlock
