import TruthLib.RigidityArithmeticUpperSatProofBoundedBlock
import TruthLib.RigidityArithmeticUpperSatCode

/-! Literal first Sigma reader proof on a homogeneous prefix.
The block length lives in the arithmetic model; only the number of
alternations (one) is externally fixed. No front-end normalization
or arbitrary internal cutoff comparison is claimed here. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 650000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- This helper quotes a standard finite arithmetic formula proved in
all PA models, then actually specializes inside the native checker. -/
theorem tprovable_subst_of_PA_models {n : ℕ} {F : ArithmeticSemisentence n}
    (h : ∀ (W : Type) [ORingStructure W] [W↓[ℒₒᵣ] ⊧* 𝗣𝗔] (v : Fin n → W), W ⊧/v F)
    (w : Bootstrapping.SemitermVec M ℒₒᵣ n 0) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ (⌜F⌝ : Bootstrapping.Semiformula M ℒₒᵣ n).subst w :=
  tprovable_subst_of_allClosure (𝗣𝗔 : ArithmeticTheory) w <| internal_provable_of_outer_provable <|
    complete 𝗣𝗔 _ fun W _ _ ↦ by simpa [models_iff] using h W

theorem append_right_nil (v : M) : append v 0 = v := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin t v ih => simp [ih]

noncomputable def oneSigmaReaderSyntax (G : ArithmeticSemisentence 6) (R : ArithmeticSemisentence 3) :
    ArithmeticSemisentence 3 :=
  “v e p. ∃ u w z, !G z w u v e p ∧ !R w z p”

noncomputable def oneSigmaReaderTemplate : ArithmeticSemisentence 3 :=
  oneSigmaReaderSyntax sigmaGuard baseReader

private theorem oneSigmaReaderSyntax_code (G : ArithmeticSemisentence 6) (R : ArithmeticSemisentence 3) :
    (⌜oneSigmaReaderSyntax G R⌝ : M) = sigmaStep ⌜G⌝ ⌜R⌝ := by
  have hid : (![ #0,#1,#2,#3,#4,#5] : Fin 6 → ArithmeticSemiterm Empty 6) =
      (fun i => #i) := by
    apply funext
    simp [Fin.forall_fin_succ]
  have hG : (G ⇜ ![#0,#1,#2,#3,#4,#5]) = G := by
    change Rew.subst ![#0,#1,#2,#3,#4,#5] ▹ G = G
    rw [hid,Rew.subst_eq_id,ReflectiveRewriting.id_app]
  simp [oneSigmaReaderSyntax, sigmaStep,childArgs,Sentence.quote_eq,typed_quote_rew_subst,
    Matrix.vecHead,Matrix.vecTail,hG]

theorem oneSigmaReaderTemplate_code :
    (⌜oneSigmaReaderTemplate⌝ : M) = sigmaReaderCode (1:M) := by
  rw [show (1:M)=0+1 by simp,sigmaReader_succ,piReader_zero]
  exact oneSigmaReaderSyntax_code sigmaGuard baseReader

noncomputable def oneSigmaRunGuard : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “v k. !runGraph k 0 v ∧ !lenDef k v”

theorem oneSigmaRunGuard_iff (v k : M) :
    (M ⊧/![v,k] oneSigmaRunGuard.val) ↔ k = run 0 v ∧ k = len v := by
  simp [oneSigmaRunGuard,runGraph_iff,Matrix.comp_vecCons'']

noncomputable def oneSigmaReaderCompare : ArithmeticSemisentence 3 :=
  “v k p. !oneSigmaRunGuard.val v k →
    (!oneSigmaReaderTemplate v 0 p ↔ ∃ s, !lenDef.val k s ∧ !boundedSatisfied.sigma.val s p)”

theorem eval_oneSigmaReaderTemplate (v e p : M) :
    (M ⊧/![v,e,p] oneSigmaReaderTemplate) ↔
      ∃ u w z, Transition 0 v e u w z ∧ w=0 ∧ BoundedSatisfied z p := by
  have hg (u w z : M) := eval_sigmaGuard z w u v e p
  have hb (w z : M) := eval_baseReader w z p
  simp [oneSigmaReaderTemplate,oneSigmaReaderSyntax,Matrix.comp_vecCons'',hg,hb]

theorem eval_oneSigmaReaderCompare (v k p : M) :
    M ⊧/![v,k,p] oneSigmaReaderCompare := by
  have hσ (s : M) : (M ⊧/![s,p] boundedSatisfied.sigma.val) ↔ BoundedSatisfied s p :=
    (BoundedSatisfied.defined (V := M)).iff_delta_sigma
  have he : (k = run 0 v ∧ k = len v) →
      ((∃ u w z, Transition 0 v 0 u w z ∧ w=0 ∧ BoundedSatisfied z p) ↔
        ∃ s, k = len s ∧ BoundedSatisfied s p) := by
    intro ⟨hr,hl⟩
    constructor
    · rintro ⟨u,w,z,hT,hw,hs⟩
      simp only [Transition,←hr,←hl,tsub_self,takeLast_zero,append_right_nil] at hT
      exact ⟨u,hT.1.symm,hT.2.2 ▸ hs⟩
    · rintro ⟨s,hs,hs'⟩
      refine ⟨s,0,s,?_,rfl,hs'⟩
      simp [Transition,←hr,←hl,hs,append_right_nil]
  simpa [oneSigmaReaderCompare,LogicalConnective.Prop.arrow_eq,LogicalConnective.Prop.iff_eq,
    oneSigmaRunGuard_iff,eval_oneSigmaReaderTemplate,Matrix.comp_vecCons'',hσ] using he

noncomputable def oneSigmaReaderNative (v p : M) : Formula M ℒₒᵣ :=
  (⌜oneSigmaReaderTemplate⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst ![𝕹 v,𝕹 0,𝕹 p]

private theorem oneSigmaReaderNative_val_of (F : ArithmeticSemisentence 3) (v p : M) :
    ((⌜F⌝ : Bootstrapping.Semiformula M ℒₒᵣ 3).subst
      (![𝕹 v,𝕹 0,𝕹 p] : Bootstrapping.SemitermVec M ℒₒᵣ 3 0)).val =
    subst ℒₒᵣ ?[numeral v,numeral 0,numeral p] (⌜F⌝ : M) := by
  simp [Sentence.quote_eq,Matrix.vecHead,Matrix.vecTail]

theorem oneSigmaReaderNative_val (v p : M) :
    (oneSigmaReaderNative v p).val = subst ℒₒᵣ ?[numeral v,numeral 0,numeral p] (sigmaReaderCode (1:M)) :=
  (oneSigmaReaderNative_val_of oneSigmaReaderTemplate v p).trans <|
    congrArg (subst ℒₒᵣ ?[numeral v,numeral 0,numeral p]) oneSigmaReaderTemplate_code

theorem tprovable_oneSigmaReaderCompare (v k p : M) (hr : k = run 0 v) (hl : k = len v) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ oneSigmaReaderNative v p 🡘
      packedRawExistential k (nativeRawBoundedSat p (Bootstrapping.Semiterm.bvar (0:Fin 1))) := by
  have h := tprovable_subst_of_PA_models (F := oneSigmaReaderCompare)
    (fun W _ _ e => by
      have he : (![e 0,e 1,e 2] : Fin 3 → W) = e := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        refine Fin.cases rfl (fun l => ?_) j
        have hl : l = 0 := Fin.eq_zero l
        subst l
        rfl
      exact (congrArg (fun x : Fin 3 → W => W ⊧/x oneSigmaReaderCompare) he).mp
        (eval_oneSigmaReaderCompare (e 0) (e 1) (e 2)))
    (![𝕹 v,𝕹 k,𝕹 p] : Bootstrapping.SemitermVec M ℒₒᵣ 3 0)
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⌜oneSigmaRunGuard.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 v,𝕹 k] 🡒
      (oneSigmaReaderNative v p 🡘
        packedRawExistential k (nativeRawBoundedSat p (Bootstrapping.Semiterm.bvar (0:Fin 1)))) := by
    simpa [oneSigmaReaderCompare,oneSigmaReaderNative,packedRawExistential,nativeRawBoundedSat,
      rawTupleLenBound,typed_quote_rew_subst,Bootstrapping.Semiformula.substs_substs,
      Matrix.vecHead,Matrix.vecTail,Bootstrapping.SemitermVec.q] using h
  have g := tprovable_subst_numeral_of_sigma1 (T := (𝗣𝗔 : ArithmeticTheory)) oneSigmaRunGuard
    (w := ![v,k]) ((oneSigmaRunGuard_iff v k).mpr ⟨hr,hl⟩)
  rw [numeral_vec_two] at g
  exact h' ⨀ g

theorem provable_homogeneous_exists_iff_literal_reader {v k p : M}
    (hp : (ℒₒᵣ).IsSemisentence k p) (hb : IsBounded p) (hr : k = run 0 v) (hl : k = len v) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ (qqExss p k)
      (subst ℒₒᵣ ?[numeral v,numeral 0,numeral p] (sigmaReaderCode 1))) := by
  let P : Formula M ℒₒᵣ := ⟨qqExss p k,IsSemiformula.qqExss (by simpa using hp.isSemiformula)⟩
  let Q := packedRawExistential k (nativeRawBoundedSat p (Bootstrapping.Semiterm.bvar (0:Fin 1)))
  have hP : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡘 Q :=
    tprovable_iff_provable.mpr (provable_boundedBlock_raw_iff hp hb)
  have hr' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ oneSigmaReaderNative v p 🡘 Q :=
    tprovable_oneSigmaReaderCompare v k p hr hl
  have hh : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ P 🡘 oneSigmaReaderNative v p := by
    generalize P = X at hP ⊢
    generalize Q = Y at hP hr'
    generalize oneSigmaReaderNative v p = Z at hr' ⊢
    cl_prover [hP,hr']
  rw [←oneSigmaReaderNative_val]
  exact tprovable_iff_provable.mp hh

end TruthLib.RigidityArithmeticUpper.SatBlock
