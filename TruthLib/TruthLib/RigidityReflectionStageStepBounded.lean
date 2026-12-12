import TruthLib.RigidityReflectionMacroBounded
import TruthLib.RigidityNativeNumeralParamStep

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
attribute [local irreducible] nativeNumeralParamStep Macro.boundedGraph

private noncomputable def stageSigmaCode : ℕ := ⌜sigmaTemplate⌝
private noncomputable def stagePiCode : ℕ := ⌜piTemplate⌝

def numParamBounded : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “K c f y. ∃ N < K, ∃ C < K, ∃ B < K, !nativeNumeralParamStep N C B c f y”

attribute [local irreducible] numParamBounded
def stagePairOut : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “z s p u v. ∃ s' <⁺ z, ∃ p' <⁺ z, !qqOrDef s' s u ∧ !qqOrDef p' p v ∧ !pairDef z s' p'”

attribute [local irreducible] stagePairOut
def stageOutputs : 𝚺ᴬ₀.Semisentence 7 := .mkSigma
  “K c s p q r z. ∃ u < K, !numParamBounded K c q u ∧
    ∃ v < K, !numParamBounded K c r v ∧ !stagePairOut z s p u v”

attribute [local irreducible] stageOutputs
noncomputable def stageStepParam : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “K z x q r. ∃ s <⁺ x, ∃ p <⁺ x, !pairDef x s p ∧
    ∃ c < K, !provM.boundedGraph K c s p ∧ !stageOutputs K c s p q r z”

attribute [local irreducible] stageStepParam
noncomputable def stageFixedCodes : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “q r. q = ↑stageSigmaCode ∧ r = ↑stagePiCode”

attribute [local irreducible] stageFixedCodes
noncomputable def stageStepBounded : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “K z x. ∃ q < K, ∃ r < K, !stageFixedCodes q r ∧ !stageStepParam K z x q r”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem stageQuote_legal (f : ArithmeticSemisentence 2) :
    IsUFormula ℒₒᵣ (↑(⌜f⌝ : ℕ) : V) := by
  have h : IsSemiformula ℒₒᵣ (2 : V) (↑(⌜f⌝ : ℕ) : V) := by
    simpa [Sentence.quote_eq_encode] using (Sentence.quote_isSemiformula (V := V) f)
  exact h.isUFormula

private theorem stageSigmaCode_legal : IsUFormula ℒₒᵣ (↑stageSigmaCode : V) :=
  stageQuote_legal sigmaTemplate

private theorem stagePiCode_legal : IsUFormula ℒₒᵣ (↑stagePiCode : V) :=
  stageQuote_legal piTemplate

attribute [local irreducible] stageSigmaCode stagePiCode

private theorem nativeNumParams_complete (x p : V) (hp : IsUFormula ℒₒᵣ p) :
    ∃ N C B : V, V ⊧/![N,C,B,x,p,substNumeralParams 1 p x] nativeNumeralParamStep.val := by
  have hvec : IsUTermVec ℒₒᵣ 2 (?[numeral x,^#0] : V) :=
      IsUTermVec.two_iff.mpr ⟨_,_,by simp,by simp,rfl⟩
  have hlen : IsUTermVec ℒₒᵣ (len (?[numeral x,^#0] : V)) (?[numeral x,^#0] : V) := by
    rwa [← hvec.lh]
  obtain ⟨C,B,hC⟩ := substCertificate_complete (?[numeral x,^#0]) p hlen hp
  obtain ⟨N,hN⟩ := nativeNumeralParamStep_from_subst _ _ _ _ _ hC
  refine ⟨N,C,B,?_⟩
  have e : substNumeralParams 1 p x = subst ℒₒᵣ (?[numeral x,^#0]) p := by
    simp [substNumeralParams,matrixToVec_succ,Matrix.vecHead,Matrix.vecTail]
  exact e.symm ▸ hN

private theorem numParamBounded_eval (K c f y : V) :
    (V ⊧/![K,c,f,y] numParamBounded.val) ↔
      ∃ N < K, ∃ C < K, ∃ B < K, V ⊧/![N,C,B,c,f,y] nativeNumeralParamStep.val := by
  simp [numParamBounded,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]


theorem stagePairOut_eval (z s p u v : V) :
    (V ⊧/![z,s,p,u,v] stagePairOut.val) ↔ z = ⟪s ^⋎ u,p ^⋎ v⟫ := by
  simp [stagePairOut,Semiformula.Evalb]
  constructor
  · rintro ⟨_,_,e⟩
    exact e
  · intro e
    exact ⟨e ▸ le_pair_left _ _,e ▸ le_pair_right _ _,e⟩

private theorem stageOutputs_eval (K c s p q r z : V) :
    (V ⊧/![K,c,s,p,q,r,z] stageOutputs.val) ↔
    ∃ u < K, ∃ N < K, ∃ C < K, ∃ B < K,
      (V ⊧/![N,C,B,c,q,u] nativeNumeralParamStep.val) ∧
    ∃ v < K, ∃ N' < K, ∃ C' < K, ∃ B' < K,
      (V ⊧/![N',C',B',c,r,v] nativeNumeralParamStep.val) ∧ z = ⟪s ^⋎ u,p ^⋎ v⟫ := by
  simp [stageOutputs,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,numParamBounded_eval,stagePairOut_eval]
  constructor
  · rintro ⟨u,hu,⟨N,hN,C,hC,B,hB,e⟩,v,hv,⟨N',hN',C',hC',B',hB',e'⟩,he⟩
    exact ⟨u,hu,N,hN,C,hC,B,hB,e,v,hv,N',hN',C',hC',B',hB',e',he⟩
  · rintro ⟨u,hu,N,hN,C,hC,B,hB,e,v,hv,N',hN',C',hC',B',hB',e',he⟩
    exact ⟨u,hu,⟨N,hN,C,hC,B,hB,e⟩,v,hv,⟨N',hN',C',hC',B',hB',e'⟩,he⟩

private theorem stageStepParam_eval (K z x q r : V) :
    (V ⊧/![K,z,x,q,r] stageStepParam.val) ↔
    ∃ s ≤ x, ∃ p ≤ x, x = ⟪s,p⟫ ∧
    ∃ c < K, (V ⊧/![K,c,s,p] provM.boundedGraph.val) ∧
      V ⊧/![K,c,s,p,q,r,z] stageOutputs.val := by
  simp [stageStepParam,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private theorem stageFixedCodes_eval (q r : V) :
    (V ⊧/![q,r] stageFixedCodes.val) ↔ q = (↑stageSigmaCode : V) ∧ r = (↑stagePiCode : V) := by
  simp [stageFixedCodes,Semiformula.Evalb,Matrix.empty_eq,numeral_eq_natCast]

private theorem stageStepBounded_eval (K z x : V) :
    (V ⊧/![K,z,x] stageStepBounded.val) ↔
    (↑stageSigmaCode : V) < K ∧ (↑stagePiCode : V) < K ∧
    ∃ s ≤ x, ∃ p ≤ x, x = ⟪s,p⟫ ∧
    ∃ c < K, (V ⊧/![K,c,s,p] provM.boundedGraph.val) ∧
    ∃ u < K, ∃ N < K, ∃ C < K, ∃ B < K,
      (V ⊧/![N,C,B,c,↑stageSigmaCode,u] nativeNumeralParamStep.val) ∧
    ∃ v < K, ∃ N' < K, ∃ C' < K, ∃ B' < K,
      (V ⊧/![N',C',B',c,↑stagePiCode,v] nativeNumeralParamStep.val) ∧
      z = ⟪s ^⋎ u,p ^⋎ v⟫ := by
  simp [stageStepBounded,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,stageFixedCodes_eval,stageStepParam_eval]
  intro _ _
  constructor
  · rintro ⟨s,hs,p,hp,hx,c,hc,hg,h⟩
    exact ⟨s,hs,p,hp,hx,c,hc,hg,(stageOutputs_eval _ _ _ _ _ _ _).mp h⟩
  · rintro ⟨s,hs,p,hp,hx,c,hc,hg,h⟩
    exact ⟨s,hs,p,hp,hx,c,hc,hg,(stageOutputs_eval _ _ _ _ _ _ _).mpr h⟩

theorem stageStepBounded_mono {K D z x : V} (hKD : K ≤ D)
    (h : V ⊧/![K,z,x] stageStepBounded.val) :
    V ⊧/![D,z,x] stageStepBounded.val := by
  obtain ⟨hqs,hqp,s,hs,p,hp,xh,c,hc,hg,u,hu,N,hN,C,hC,B,hB,hU,
    v,hv,N',hN',C',hC',B',hB',hV,e⟩ := (stageStepBounded_eval _ _ _).mp h
  exact (stageStepBounded_eval _ _ _).mpr ⟨hqs.trans_le hKD,hqp.trans_le hKD,s,hs,p,hp,xh,c,hc.trans_le hKD,
    provM.boundedGraph_mono hKD hg,u,hu.trans_le hKD,N,hN.trans_le hKD,C,hC.trans_le hKD,B,hB.trans_le hKD,hU,
    v,hv.trans_le hKD,N',hN'.trans_le hKD,C',hC'.trans_le hKD,B',hB'.trans_le hKD,hV,e⟩

theorem stageStepBounded_sound (K z x : V)
    (hs : IsSemiformula ℒₒᵣ 1 (π₁ x)) (hp : IsSemiformula ℒₒᵣ 1 (π₂ x))
    (h : V ⊧/![K,z,x] stageStepBounded.val) :
    z = modelStageStep x := by
  obtain ⟨_,_,s,_,p,_,rfl,c,_,hc,u,_,N,_,C,_,B,_,hU,v,_,N',_,C',_,B',_,hV,rfl⟩ :=
    (stageStepBounded_eval _ _ _).mp h
  have h₁ : c = provM.modelRaw s p :=
    (provM.boundedGraph_exact c s p (by simpa using hs) (by simpa using hp)).mp ⟨K,hc⟩
  have h₂ := nativeNumeralParamStep_sound N C B c _ u stageSigmaCode_legal hU
  have h₃ := nativeNumeralParamStep_sound N' C' B' c _ v stagePiCode_legal hV
  subst c
  subst u
  subst v
  simp only [modelStageStep,pi₁_pair,pi₂_pair,stageSigmaCode,stagePiCode]
  rfl

theorem stageStepBounded_complete (x : V)
    (hs : IsSemiformula ℒₒᵣ 1 (π₁ x)) (hp : IsSemiformula ℒₒᵣ 1 (π₂ x)) :
    ∃ K : V, V ⊧/![K,modelStageStep x,x] stageStepBounded.val := by
  let s := π₁ x
  let p := π₂ x
  let c := provM.modelRaw s p
  let sf : V := ↑stageSigmaCode
  let pf : V := ↑stagePiCode
  let u := substNumeralParams 1 sf c
  let v := substNumeralParams 1 pf c
  obtain ⟨D,hD⟩ := (provM.boundedGraph_exact c s p hs hp).mpr rfl
  obtain ⟨N,C,B,hU⟩ := nativeNumParams_complete c sf
    stageSigmaCode_legal
  obtain ⟨N',C',B',hV⟩ := nativeNumParams_complete c pf
    stagePiCode_legal
  let L : V := ⟪D,c,u,N,C,B,v,N',C',B',sf,pf⟫
  let K := L+1
  have hx : x = ⟪s,p⟫ := by simp [s,p]
  have he : modelStageStep x = ⟪s ^⋎ u,p ^⋎ v⟫ := by
    simp only [u,v,sf,pf,stageSigmaCode,stagePiCode]
    rfl
  have h0 : D < K := lt_succ_iff_le.mpr (le_pair_left _ _)
  have h1 : c < K := lt_succ_iff_le.mpr ((le_pair_left _ _).trans (le_pair_right _ _))
  have h2 : u < K := lt_succ_iff_le.mpr (((le_pair_left _ _).trans (le_pair_right _ _)).trans (le_pair_right _ _))
  have h3 : N < K := lt_succ_iff_le.mpr ((((le_pair_left _ _).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _))
  have h4 : C < K := lt_succ_iff_le.mpr (((((le_pair_left _ _).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _))
  have h5 : B < K := lt_succ_iff_le.mpr ((((((le_pair_left _ _).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _))
  have h6 : v < K := lt_succ_iff_le.mpr (((((((le_pair_left _ _).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _))
  have h7 : N' < K := lt_succ_iff_le.mpr ((((((((le_pair_left _ _).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _))
  have h8 : C' < K := lt_succ_iff_le.mpr (((((((((le_pair_left _ _).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _))
  have h9 : B' < K := lt_succ_iff_le.mpr ((((((((((le_pair_left _ _).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _))
  have h10 : sf < K := lt_succ_iff_le.mpr (((((((((((le_pair_left _ _).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _))
  have h11 : pf < K := lt_succ_iff_le.mpr ((((((((((((le_rfl).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _)).trans (le_pair_right _ _))
  have hsp : s ≤ x := hx ▸ le_pair_left s p
  have hpp : p ≤ x := hx ▸ le_pair_right s p
  exact ⟨K,(stageStepBounded_eval _ _ _).mpr
    ⟨h10,h11,s,hsp,p,hpp,hx,c,h1,provM.boundedGraph_mono h0.le hD,
      u,h2,N,h3,C,h4,B,h5,hU,v,h6,N',h7,C',h8,B',h9,hV,he⟩⟩

theorem stageStepBounded_exact (z x : V)
    (hs : IsSemiformula ℒₒᵣ 1 (π₁ x)) (hp : IsSemiformula ℒₒᵣ 1 (π₂ x)) :
    (∃ K : V, V ⊧/![K,z,x] stageStepBounded.val) ↔ z = modelStageStep x := by
  constructor
  · rintro ⟨K,h⟩
    exact stageStepBounded_sound K z x hs hp h
  · rintro rfl
    exact stageStepBounded_complete x hs hp

#print axioms stageStepBounded_exact
#print axioms stageStepBounded_mono
end
end TruthLib.RigidityFullReflection
