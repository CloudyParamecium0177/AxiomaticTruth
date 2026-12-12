import TruthLib.SlotDictionaryLiteralCheck
import TruthLib.SlotDictionaryIndCheck
import TruthLib.SlotDictionaryRowCheck
import TruthLib.SlotDictionarySources

namespace TruthLib.RigidityFullReflection.SlotDictionary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 350000
set_option maxRecDepth 4000
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
open TruthLib.RigidityCompactLiteral RigidityCompactStages

open slotLiteralAxioms

noncomputable def actualSources : Sources where
  minus := nativePAMinusList.map (fun a => quoteData (formulaTree a))
  start := quoteData compactStartTree
  sigma := templateData slotSigmaPlan
  pi := templateData slotPiPlan
  prov := recipeData provM
  sub := recipeData substsGraphRecipe

attribute [local irreducible] nativePAMinusList compactStartTree slotSigmaPlan slotPiPlan provM substsGraphRecipe
  compactPAInstanceMatrix compactPAAxiomCertificate nativeDirectProofMatrix directProofRow
  slotLiteralTracePacked slotLiteralTrace slotLiteralTraceRow slotLiteralStep compactStepParam
  nativePAInductionCertificate compactQuoteList stageOutputs nativePaddingCertificate
  compactStageAxWitness compactAxiomRow

theorem paAxiom_exact (a0 a1 : V) :
    (actualSources.paAxiom).holds ![a0,a1] ↔ V ⊧/![a0,a1] (compactPAAxiomCertificate).val := by
  simp [Sources.paAxiom,compactPAAxiomCertificate,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    actualSources,quoteList_exact,dnativePAInductionCertificate_exact,push,Semiformula.Evalb,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]
  all_goals simp [Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms paAxiom_exact
attribute [local irreducible] Sources.paAxiom

theorem paRow_exact (K i S : V) :
    actualSources.paRow.holds ![K,i,S] ↔ V ⊧/![K,i,S] (directProofRow compactPAAxiomCertificate).val :=
  concreteRow_exact actualSources.paAxiom compactPAAxiomCertificate paAxiom_exact K i S

#print axioms paRow_exact
attribute [local irreducible] Sources.paRow

attribute [local irreducible] actualSources dnativeSingleNumeralSubst dscopedFormulaCertificate
    nativeSingleNumeralSubst scopedFormulaCertificate

private theorem paMatrix_program (s : Sources) (w d p : V) :
    s.paMatrix.holds ![w,d,p] ↔
    ∃ S < w+1, ∃ B < w+1, dpairDef.holds ![w,S,B] ∧ dbitDef.holds ![d,S] ∧
      (∃ f < B, dfstIdxDef.holds ![f,d] ∧ dinsertDef.holds ![f,p,0]) ∧
        (∀ i < S, dbitDef.holds ![i,S] → ∃ K < B, s.paRow.holds ![K,i,S]) := by
  simp only [Sources.paMatrix,MacroFormula.holds,ATPortableBounded.Term.val,
    allLt_eval,mImp_eval,call2_eval,call3_eval,push]
  all_goals rfl

#print axioms paMatrix_program

private theorem paMatrix_source (ax : 𝚺ᴬ₀.Semisentence 2) (w d p : V) :
    (V ⊧/![w,d,p] (nativeDirectProofMatrix ax).val) ↔
    ∃ S < w+1, ∃ B < w+1, (V ⊧/![w,S,B] pairDef.val) ∧ (V ⊧/![d,S] bitDef.val) ∧
      (∃ f < B, (V ⊧/![f,d] fstIdxDef.val) ∧ (V ⊧/![f,p,0] insertDef.val)) ∧
        (∀ i < S, (V ⊧/![i,S] bitDef.val) → ∃ K < B, V ⊧/![K,i,S] (directProofRow ax).val) := by
  simp [nativeDirectProofMatrix,Semiformula.Evalb,← le_iff_lt_succ,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]

#print axioms paMatrix_source

private theorem paMatrix_aux (s : Sources) (ax : 𝚺ᴬ₀.Semisentence 2)
    (h : ∀ K i S : V, s.paRow.holds ![K,i,S] ↔ V ⊧/![K,i,S] (directProofRow ax).val)
    (w d p : V) :
    s.paMatrix.holds ![w,d,p] ↔ V ⊧/![w,d,p] (nativeDirectProofMatrix ax).val := by
  rw [paMatrix_program,paMatrix_source]
  simp only [h,dpairDef_exact,dbitDef_exact,dfstIdxDef_exact,dinsertDef_exact]

#print axioms paMatrix_aux

theorem paMatrix_exact (a0 a1 a2 : V) :
    (actualSources.paMatrix).holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] (nativeDirectProofMatrix compactPAAxiomCertificate).val :=
  paMatrix_aux actualSources compactPAAxiomCertificate paRow_exact a0 a1 a2

#print axioms paMatrix_exact
attribute [local irreducible] Sources.paMatrix

attribute [local irreducible] Recipe.graph Quotation.graph Template.graph CodeTree.graph
  Macro.compactBoundedGraph SlotPlan.graph dstageOutputs dnativePaddingCertificate

private theorem paInstance_program (s : Sources) (K p c : V) :
    s.paInstance.holds ![K,p,c] ↔
    ∃ n < K, ∃ F < K, ∃ G < K, dscopedFormulaCertificate.holds ![F,G,n,p] ∧
    ∃ N < K, ∃ C < K, ∃ B < K, ∃ y < K, dnativeSingleNumeralSubst.holds ![N,C,B,c,p,y] ∧
    ∃ d < K, ∃ W < K, s.paMatrix.holds ![W,d,y] := by
  simp only [Sources.paInstance,MacroFormula.holds,ATPortableBounded.Term.val,ATPortableBounded.Formula.holds,
    allLt_eval,mImp_eval,rowOr_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,push]
  all_goals rfl

#print axioms paInstance_program

private theorem paInstance_source (K p c : V) :
    (V ⊧/![K,p,c] compactPAInstanceMatrix.val) ↔
    ∃ n < K, ∃ F < K, ∃ G < K, (V ⊧/![F,G,n,p] scopedFormulaCertificate.val) ∧
    ∃ N < K, ∃ C < K, ∃ B < K, ∃ y < K, (V ⊧/![N,C,B,c,p,y] nativeSingleNumeralSubst.val) ∧
    ∃ d < K, ∃ W < K, (V ⊧/![W,d,y] (nativeDirectProofMatrix compactPAAxiomCertificate).val) := by
  simp [compactPAInstanceMatrix,Semiformula.Evalb,← le_iff_lt_succ,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]
  all_goals rfl

#print axioms paInstance_source

theorem paInstance_exact (K p c : V) :
    actualSources.paInstance.holds ![K,p,c] ↔ V ⊧/![K,p,c] compactPAInstanceMatrix.val := by
  rw [paInstance_program,paInstance_source]
  simp only [dscopedFormulaCertificate_exact,dnativeSingleNumeralSubst_exact,paMatrix_exact]

#print axioms paInstance_exact
attribute [local irreducible] Sources.paInstance

private theorem prov_exact (K z s p : V) :
    actualSources.prov.graph.holds ![K,z,s,p] ↔ V ⊧/![K,z,s,p] provM.compactBoundedGraph.val :=
  by unfold actualSources; exact recipeData_exact provM K z s p

private theorem stepParam_program (s : Sources) (K z x q r : V) :
    s.stepParam.holds ![K,z,x,q,r] ↔
    ∃ b < x+1, ∃ p < x+1, dpairDef.holds ![x,b,p] ∧
    ∃ c < K, s.prov.graph.holds ![K,c,b,p] ∧ dstageOutputs.holds ![K,c,b,p,q,r,z] := by
  simp only [Sources.stepParam,MacroFormula.holds,ATPortableBounded.Term.val,ATPortableBounded.Formula.holds,
    allLt_eval,mImp_eval,rowOr_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,push]
  all_goals rfl

#print axioms stepParam_program

private theorem stepParam_source (K z x q r : V) :
    (V ⊧/![K,z,x,q,r] compactStepParam.val) ↔
    ∃ b < x+1, ∃ p < x+1, (V ⊧/![x,b,p] pairDef.val) ∧
    ∃ c < K, (V ⊧/![K,c,b,p] provM.compactBoundedGraph.val) ∧ (V ⊧/![K,c,b,p,q,r,z] stageOutputs.val) := by
  simp [compactStepParam,Semiformula.Evalb,← le_iff_lt_succ,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]
  all_goals rfl

#print axioms stepParam_source

theorem stepParam_exact (K z x q r : V) :
    actualSources.stepParam.holds ![K,z,x,q,r] ↔ V ⊧/![K,z,x,q,r] compactStepParam.val := by
  rw [stepParam_program,stepParam_source]
  simp only [dpairDef_exact,prov_exact,dstageOutputs_exact]

#print axioms stepParam_exact
attribute [local irreducible] Sources.stepParam

private theorem sigma_exact (K q : V) :
    (Template.graph actualSources.sub actualSources.sigma).holds ![K,q] ↔
      V ⊧/![K,q] slotSigmaPlan.graph.val := by unfold actualSources; exact templateData_exact slotSigmaPlan K q
private theorem pi_exact (K q : V) :
    (Template.graph actualSources.sub actualSources.pi).holds ![K,q] ↔
      V ⊧/![K,q] slotPiPlan.graph.val := by unfold actualSources; exact templateData_exact slotPiPlan K q
private theorem start_exact (y : V) :
    actualSources.start.graph.holds ![y] ↔ V ⊧/![y] compactStartTree.graph.val :=
  by unfold actualSources; exact quoteData_exact compactStartTree y

private theorem step_program (s : Sources) (K z x : V) :
    s.step.holds ![K,z,x] ↔
    ∃ q < K, ∃ r < K, (Template.graph s.sub s.sigma).holds ![K,q] ∧ (Template.graph s.sub s.pi).holds ![K,r] ∧ s.stepParam.holds ![K,z,x,q,r] := by
  simp only [Sources.step,MacroFormula.holds,ATPortableBounded.Term.val,ATPortableBounded.Formula.holds,
    allLt_eval,mImp_eval,rowOr_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,push]
  all_goals rfl

#print axioms step_program

private theorem step_source (K z x : V) :
    (V ⊧/![K,z,x] slotLiteralStep.val) ↔
    ∃ q < K, ∃ r < K, (V ⊧/![K,q] slotSigmaPlan.graph.val) ∧ (V ⊧/![K,r] slotPiPlan.graph.val) ∧ (V ⊧/![K,z,x,q,r] compactStepParam.val) := by
  simp [slotLiteralStep,Semiformula.Evalb,← le_iff_lt_succ,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]
  all_goals rfl

#print axioms step_source

theorem step_exact (K z x : V) :
    actualSources.step.holds ![K,z,x] ↔ V ⊧/![K,z,x] slotLiteralStep.val := by
  rw [step_program,step_source]
  simp only [sigma_exact,pi_exact,stepParam_exact]

#print axioms step_exact
attribute [local irreducible] Sources.step

private theorem traceRow_program (s : Sources) (C K i y : V) :
    s.traceRow.holds ![C,K,i,y] ↔
    (i = 0 ∧ s.start.graph.holds ![y]) ∨
    (∃ j < i, i = j + 1 ∧ ∃ v < C, dmemRel.holds ![C,j,v] ∧ s.step.holds ![K,y,v]) := by
  simp only [Sources.traceRow,MacroFormula.holds,ATPortableBounded.Term.val,ATPortableBounded.Formula.holds,
    allLt_eval,mImp_eval,rowOr_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,push]
  all_goals rfl

#print axioms traceRow_program

private theorem traceRow_source (C K i y : V) :
    (V ⊧/![C,K,i,y] slotLiteralTraceRow.val) ↔
    (i = 0 ∧ (V ⊧/![y] compactStartTree.graph.val)) ∨
    (∃ j < i, i = j + 1 ∧ ∃ v < C, (V ⊧/![C,j,v] memRel.val) ∧ (V ⊧/![K,y,v] slotLiteralStep.val)) := by
  simp [slotLiteralTraceRow,Semiformula.Evalb,← le_iff_lt_succ,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]
  all_goals rfl

#print axioms traceRow_source

theorem traceRow_exact (C K i y : V) :
    actualSources.traceRow.holds ![C,K,i,y] ↔ V ⊧/![C,K,i,y] slotLiteralTraceRow.val := by
  rw [traceRow_program,traceRow_source]
  simp only [start_exact,dmemRel_exact,step_exact]

#print axioms traceRow_exact
attribute [local irreducible] Sources.traceRow

private theorem trace_program (s : Sources) (C K n c : V) :
    s.trace.holds ![C,K,n,c] ↔
    (∃ z < C, dmemRel.holds ![C,n,z] ∧ dpi₁Def.holds ![c,z]) ∧
    (∀ r < C, dbitDef.holds ![r,C] → ∃ i < r+1, ∃ y < r+1, dpairDef.holds ![r,i,y] ∧ s.traceRow.holds ![C,K,i,y]) := by
  simp only [Sources.trace,MacroFormula.holds,ATPortableBounded.Term.val,ATPortableBounded.Formula.holds,
    allLt_eval,mImp_eval,rowOr_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,push]
  all_goals rfl

#print axioms trace_program

private theorem trace_source (C K n c : V) :
    (V ⊧/![C,K,n,c] slotLiteralTrace.val) ↔
    (∃ z < C, (V ⊧/![C,n,z] memRel.val) ∧ (V ⊧/![c,z] pi₁Def.val)) ∧
    (∀ r < C, (V ⊧/![r,C] bitDef.val) → ∃ i < r+1, ∃ y < r+1, (V ⊧/![r,i,y] pairDef.val) ∧ (V ⊧/![C,K,i,y] slotLiteralTraceRow.val)) := by
  simp [slotLiteralTrace,Semiformula.Evalb,← le_iff_lt_succ,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]
  all_goals rfl

#print axioms trace_source

theorem trace_exact (C K n c : V) :
    actualSources.trace.holds ![C,K,n,c] ↔ V ⊧/![C,K,n,c] slotLiteralTrace.val := by
  rw [trace_program,trace_source]
  simp only [dmemRel_exact,dpi₁Def_exact,dbitDef_exact,dpairDef_exact,traceRow_exact]

#print axioms trace_exact
attribute [local irreducible] Sources.trace

private theorem packed_program (s : Sources) (t n c : V) :
    s.packed.holds ![t,n,c] ↔
    ∃ C < t+1, ∃ K < t+1, dpairDef.holds ![t,C,K] ∧ s.trace.holds ![C,K,n,c] := by
  simp only [Sources.packed,MacroFormula.holds,ATPortableBounded.Term.val,ATPortableBounded.Formula.holds,
    allLt_eval,mImp_eval,rowOr_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,push]
  all_goals rfl

#print axioms packed_program

private theorem packed_source (t n c : V) :
    (V ⊧/![t,n,c] slotLiteralTracePacked.val) ↔
    ∃ C < t+1, ∃ K < t+1, (V ⊧/![t,C,K] pairDef.val) ∧ (V ⊧/![C,K,n,c] slotLiteralTrace.val) := by
  simp [slotLiteralTracePacked,Semiformula.Evalb,← le_iff_lt_succ,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]
  all_goals rfl

#print axioms packed_source

theorem packed_exact (t n c : V) :
    actualSources.packed.holds ![t,n,c] ↔ V ⊧/![t,n,c] slotLiteralTracePacked.val := by
  rw [packed_program,packed_source]
  simp only [dpairDef_exact,trace_exact]

#print axioms packed_exact
attribute [local irreducible] Sources.packed

private theorem stageWitness_program (s : Sources) (b p : V) :
    s.stageWitness.holds ![b,p] ↔
    ∃ n < b+1, ∃ c < b+1, ∃ t < b+1, ∃ w < b+1, dpair₄Def.holds ![b,n,c,t,w] ∧
    s.packed.holds ![t,n,c] ∧ s.paInstance.holds ![w,c,p] := by
  simp only [Sources.stageWitness,MacroFormula.holds,ATPortableBounded.Term.val,ATPortableBounded.Formula.holds,
    allLt_eval,mImp_eval,rowOr_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,push]
  all_goals rfl

#print axioms stageWitness_program

private theorem stageWitness_source (b p : V) :
    (V ⊧/![b,p] (compactStageAxWitness compactPAInstanceCheck).val) ↔
    ∃ n < b+1, ∃ c < b+1, ∃ t < b+1, ∃ w < b+1, (V ⊧/![b,n,c,t,w] pair₄Def.val) ∧
    (V ⊧/![t,n,c] slotLiteralTracePacked.val) ∧ (V ⊧/![w,c,p] compactPAInstanceMatrix.val) := by
  simp [compactStageAxWitness,compactPAInstanceCheck,Semiformula.Evalb,← le_iff_lt_succ,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]
  all_goals rfl

#print axioms stageWitness_source

theorem stageWitness_exact (b p : V) :
    actualSources.stageWitness.holds ![b,p] ↔ V ⊧/![b,p] (compactStageAxWitness compactPAInstanceCheck).val := by
  rw [stageWitness_program,stageWitness_source]
  simp only [dpair₄Def_exact,packed_exact,paInstance_exact]

#print axioms stageWitness_exact
attribute [local irreducible] Sources.stageWitness

private theorem axiomTest_program (s : Sources) (C x : V) :
    s.axiomTest.holds ![C,x] ↔
    ∃ b < x, ∃ p < x, ∃ v < x, dqqAndDef.holds ![x,p,v] ∧
    dnativePaddingCertificate.holds ![C,b,v] ∧ s.stageWitness.holds ![b,p] := by
  simp only [Sources.axiomTest,MacroFormula.holds,ATPortableBounded.Term.val,ATPortableBounded.Formula.holds,
    allLt_eval,mImp_eval,rowOr_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,push]
  all_goals rfl

#print axioms axiomTest_program

private theorem axiomTest_source (C x : V) :
    (V ⊧/![C,x] (compactAxiomRow compactPAInstanceCheck).val) ↔
    ∃ b < x, ∃ p < x, ∃ v < x, (V ⊧/![x,p,v] qqAndDef.val) ∧
    (V ⊧/![C,b,v] nativePaddingCertificate.val) ∧ (V ⊧/![b,p] (compactStageAxWitness compactPAInstanceCheck).val) := by
  simp [compactAxiomRow,compactPAInstanceCheck,Semiformula.Evalb,← le_iff_lt_succ,Matrix.comp_vecCons',Matrix.constant_eq_singleton,
    Function.comp_def,Matrix.empty_eq,Semiterm.Operator.val,num0]
  all_goals rfl

#print axioms axiomTest_source

theorem axiomTest_exact (C x : V) :
    actualSources.axiomTest.holds ![C,x] ↔ V ⊧/![C,x] (compactAxiomRow compactPAInstanceCheck).val := by
  rw [axiomTest_program,axiomTest_source]
  simp only [dqqAndDef_exact,dnativePaddingCertificate_exact,stageWitness_exact]

#print axioms axiomTest_exact
attribute [local irreducible] Sources.axiomTest

theorem row_exact (K i S : V) :
    (shell actualSources.leaves).holds ![K,i,S] ↔
      V ⊧/![K,i,S] (directProofRow (compactAxiomRow compactPAInstanceCheck)).val :=
  concreteRow_exact actualSources.axiomTest (compactAxiomRow compactPAInstanceCheck) axiomTest_exact K i S

theorem actual_stageCut_packed (d S B : V) :
    (V ⊧/![⟪d,⟪S,B⟫⟫] slotLiteralFinal.stageCut.val) ↔
      d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
        ∀ i ∈ S, ∃ K < B, (shell actualSources.leaves).holds ![K,i,S] := by
  simp only [slotLiteralFinal.stageCut_packed,row_exact]

#print axioms row_exact
#print axioms actual_stageCut_packed

end TruthLib.RigidityFullReflection.SlotDictionary
