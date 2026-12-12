import TruthLib.SlotDictionaryRow
import TruthLib.SlotDictionarySubstCheck

namespace TruthLib.RigidityFullReflection.SlotDictionary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open TruthLib.RigidityCompactLiteral
variable (ax : MacroFormula 2) (φ : 𝚺ᴬ₀.Semisentence 2)
variable (hax : ∀ u v : V, ax.holds ![u,v] ↔ V ⊧/![u,v] φ.val)

private theorem leaf_allIntroGraph (a0 a1 a2 a3 : V) :
    ((concreteLeaves ax).allIntroGraph).holds ![a0,a1,a2,a3] ↔
      ((SlotRow.rowLeaves φ).allIntroGraph).holds ![a0,a1,a2,a3] := by
  exact (dallIntroGraph_exact a0 a1 a2 a3).trans (portableLeaf_exact allIntroGraph V ![a0,a1,a2,a3]).symm

private theorem leaf_andIntroGraph (a0 a1 a2 a3 a4 a5 : V) :
    ((concreteLeaves ax).andIntroGraph).holds ![a0,a1,a2,a3,a4,a5] ↔
      ((SlotRow.rowLeaves φ).andIntroGraph).holds ![a0,a1,a2,a3,a4,a5] := by
  exact (dandIntroGraph_exact a0 a1 a2 a3 a4 a5).trans (portableLeaf_exact andIntroGraph V ![a0,a1,a2,a3,a4,a5]).symm

private theorem leaf_axLGraph (a0 a1 a2 : V) :
    ((concreteLeaves ax).axLGraph).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).axLGraph).holds ![a0,a1,a2] := by
  exact (daxLGraph_exact a0 a1 a2).trans (portableLeaf_exact axLGraph V ![a0,a1,a2]).symm

include hax in
private theorem leaf_axiomCheck (a0 a1 : V) :
    ((concreteLeaves ax).axiomCheck).holds ![a0,a1] ↔
      ((SlotRow.rowLeaves φ).axiomCheck).holds ![a0,a1] := by
  exact (hax a0 a1).trans (portableLeaf_exact φ V ![a0,a1]).symm

private theorem leaf_axmGraph (a0 a1 a2 : V) :
    ((concreteLeaves ax).axmGraph).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).axmGraph).holds ![a0,a1,a2] := by
  exact (daxmGraph_exact a0 a1 a2).trans (portableLeaf_exact axmGraph V ![a0,a1,a2]).symm

private theorem leaf_bitSubsetDef (a0 a1 : V) :
    ((concreteLeaves ax).bitSubsetDef).holds ![a0,a1] ↔
      ((SlotRow.rowLeaves φ).bitSubsetDef).holds ![a0,a1] := by
  exact (dbitSubsetDef_exact a0 a1).trans (portableLeaf_exact bitSubsetDef V ![a0,a1]).symm

private theorem leaf_contextShiftCertificate (a0 a1 a2 : V) :
    ((concreteLeaves ax).contextShiftCertificate).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).contextShiftCertificate).holds ![a0,a1,a2] := by
  exact (dcontextShiftCertificate_exact a0 a1 a2).trans (portableLeaf_exact contextShiftCertificate V ![a0,a1,a2]).symm

private theorem leaf_cutRuleGraph (a0 a1 a2 a3 a4 : V) :
    ((concreteLeaves ax).cutRuleGraph).holds ![a0,a1,a2,a3,a4] ↔
      ((SlotRow.rowLeaves φ).cutRuleGraph).holds ![a0,a1,a2,a3,a4] := by
  exact (dcutRuleGraph_exact a0 a1 a2 a3 a4).trans (portableLeaf_exact cutRuleGraph V ![a0,a1,a2,a3,a4]).symm

private theorem leaf_exsIntroGraph (a0 a1 a2 a3 a4 : V) :
    ((concreteLeaves ax).exsIntroGraph).holds ![a0,a1,a2,a3,a4] ↔
      ((SlotRow.rowLeaves φ).exsIntroGraph).holds ![a0,a1,a2,a3,a4] := by
  exact (dexsIntroGraph_exact a0 a1 a2 a3 a4).trans (portableLeaf_exact exsIntroGraph V ![a0,a1,a2,a3,a4]).symm

private theorem leaf_fstIdxDef (a0 a1 : V) :
    ((concreteLeaves ax).fstIdxDef).holds ![a0,a1] ↔
      ((SlotRow.rowLeaves φ).fstIdxDef).holds ![a0,a1] := by
  exact (dfstIdxDef_exact a0 a1).trans (portableLeaf_exact fstIdxDef V ![a0,a1]).symm

private theorem leaf_insertDef (a0 a1 a2 : V) :
    ((concreteLeaves ax).insertDef).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).insertDef).holds ![a0,a1,a2] := by
  exact (dinsertDef_exact a0 a1 a2).trans (portableLeaf_exact insertDef V ![a0,a1,a2]).symm

private theorem leaf_memberLeaf (a0 a1 : V) :
    ((concreteLeaves ax).memberLeaf).holds ![a0,a1] ↔
      ((SlotRow.rowLeaves φ).memberLeaf).holds ![a0,a1] := by
  let raw : 𝚺ᴬ₀.Semisentence 2 := .mkSigma “x y. x ∈ y”
  change dbitDef.holds ![a0,a1] ↔ (portableLeaf raw).holds ![a0,a1]
  simp [dbitDef_exact,portableLeaf_exact,raw]

private theorem leaf_nativeFormulaSetCertificate (a0 a1 : V) :
    ((concreteLeaves ax).nativeFormulaSetCertificate).holds ![a0,a1] ↔
      ((SlotRow.rowLeaves φ).nativeFormulaSetCertificate).holds ![a0,a1] := by
  exact (dnativeFormulaSetCertificate_exact a0 a1).trans (portableLeaf_exact nativeFormulaSetCertificate V ![a0,a1]).symm

private theorem leaf_nativeFreeCertificate (a0 a1 a2 : V) :
    ((concreteLeaves ax).nativeFreeCertificate).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).nativeFreeCertificate).holds ![a0,a1,a2] := by
  exact (dnativeFreeCertificate_exact a0 a1 a2).trans (portableLeaf_exact nativeFreeCertificate V ![a0,a1,a2]).symm

private theorem leaf_nativeSingleTermSubst (a0 a1 a2 a3 a4 : V) :
    ((concreteLeaves ax).nativeSingleTermSubst).holds ![a0,a1,a2,a3,a4] ↔
      ((SlotRow.rowLeaves φ).nativeSingleTermSubst).holds ![a0,a1,a2,a3,a4] := by
  exact (dnativeSingleTermSubst_exact a0 a1 a2 a3 a4).trans (portableLeaf_exact nativeSingleTermSubst V ![a0,a1,a2,a3,a4]).symm

private theorem leaf_negCertificate (a0 a1 a2 : V) :
    ((concreteLeaves ax).negCertificate).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).negCertificate).holds ![a0,a1,a2] := by
  exact (dnegCertificate_exact a0 a1 a2).trans (portableLeaf_exact negCertificate V ![a0,a1,a2]).symm

private theorem leaf_orIntroGraph (a0 a1 a2 a3 a4 : V) :
    ((concreteLeaves ax).orIntroGraph).holds ![a0,a1,a2,a3,a4] ↔
      ((SlotRow.rowLeaves φ).orIntroGraph).holds ![a0,a1,a2,a3,a4] := by
  exact (dorIntroGraph_exact a0 a1 a2 a3 a4).trans (portableLeaf_exact orIntroGraph V ![a0,a1,a2,a3,a4]).symm

private theorem leaf_qqAllDef (a0 a1 : V) :
    ((concreteLeaves ax).qqAllDef).holds ![a0,a1] ↔
      ((SlotRow.rowLeaves φ).qqAllDef).holds ![a0,a1] := by
  exact (dqqAllDef_exact a0 a1).trans (portableLeaf_exact qqAllDef V ![a0,a1]).symm

private theorem leaf_qqAndDef (a0 a1 a2 : V) :
    ((concreteLeaves ax).qqAndDef).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).qqAndDef).holds ![a0,a1,a2] := by
  exact (dqqAndDef_exact a0 a1 a2).trans (portableLeaf_exact qqAndDef V ![a0,a1,a2]).symm

private theorem leaf_qqExsDef (a0 a1 : V) :
    ((concreteLeaves ax).qqExsDef).holds ![a0,a1] ↔
      ((SlotRow.rowLeaves φ).qqExsDef).holds ![a0,a1] := by
  exact (dqqExsDef_exact a0 a1).trans (portableLeaf_exact qqExsDef V ![a0,a1]).symm

private theorem leaf_qqOrDef (a0 a1 a2 : V) :
    ((concreteLeaves ax).qqOrDef).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).qqOrDef).holds ![a0,a1,a2] := by
  exact (dqqOrDef_exact a0 a1 a2).trans (portableLeaf_exact qqOrDef V ![a0,a1,a2]).symm

private theorem leaf_qqVerumDef (a0 : V) :
    ((concreteLeaves ax).qqVerumDef).holds ![a0] ↔
      ((SlotRow.rowLeaves φ).qqVerumDef).holds ![a0] := by
  exact (dqqVerumDef_exact a0).trans (portableLeaf_exact qqVerumDef V ![a0]).symm

private theorem leaf_scopedFormulaCertificate (a0 a1 a2 a3 : V) :
    ((concreteLeaves ax).scopedFormulaCertificate).holds ![a0,a1,a2,a3] ↔
      ((SlotRow.rowLeaves φ).scopedFormulaCertificate).holds ![a0,a1,a2,a3] := by
  exact (dscopedFormulaCertificate_exact a0 a1 a2 a3).trans (portableLeaf_exact scopedFormulaCertificate V ![a0,a1,a2,a3]).symm

private theorem leaf_scopedTermCertificate (a0 a1 a2 : V) :
    ((concreteLeaves ax).scopedTermCertificate).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).scopedTermCertificate).holds ![a0,a1,a2] := by
  exact (dscopedTermCertificate_exact a0 a1 a2).trans (portableLeaf_exact scopedTermCertificate V ![a0,a1,a2]).symm

private theorem leaf_shiftRuleGraph (a0 a1 a2 : V) :
    ((concreteLeaves ax).shiftRuleGraph).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).shiftRuleGraph).holds ![a0,a1,a2] := by
  exact (dshiftRuleGraph_exact a0 a1 a2).trans (portableLeaf_exact shiftRuleGraph V ![a0,a1,a2]).symm

private theorem leaf_verumIntroGraph (a0 a1 : V) :
    ((concreteLeaves ax).verumIntroGraph).holds ![a0,a1] ↔
      ((SlotRow.rowLeaves φ).verumIntroGraph).holds ![a0,a1] := by
  exact (dverumIntroGraph_exact a0 a1).trans (portableLeaf_exact verumIntroGraph V ![a0,a1]).symm

private theorem leaf_wkRuleGraph (a0 a1 a2 : V) :
    ((concreteLeaves ax).wkRuleGraph).holds ![a0,a1,a2] ↔
      ((SlotRow.rowLeaves φ).wkRuleGraph).holds ![a0,a1,a2] := by
  exact (dwkRuleGraph_exact a0 a1 a2).trans (portableLeaf_exact wkRuleGraph V ![a0,a1,a2]).symm

include hax in
theorem concreteRow_exact (K i S : V) :
    (shell (concreteLeaves ax)).holds ![K,i,S] ↔ V ⊧/![K,i,S] (directProofRow φ).val := by
  rw [← SlotRow.shell_exact]
  simp only [shell,formatCase,axLCase,verumCase,andIntroCase,orIntroCase,allIntroCase,exsIntroCase,weakCase,shiftCase,cutCase,axiomCase,
    rowOr_eval,MacroFormula.holds,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,
    leaf_allIntroGraph ax φ,
    leaf_andIntroGraph ax φ,
    leaf_axLGraph ax φ,
    leaf_axiomCheck ax φ hax,
    leaf_axmGraph ax φ,
    leaf_bitSubsetDef ax φ,
    leaf_contextShiftCertificate ax φ,
    leaf_cutRuleGraph ax φ,
    leaf_exsIntroGraph ax φ,
    leaf_fstIdxDef ax φ,
    leaf_insertDef ax φ,
    leaf_memberLeaf ax φ,
    leaf_nativeFormulaSetCertificate ax φ,
    leaf_nativeFreeCertificate ax φ,
    leaf_nativeSingleTermSubst ax φ,
    leaf_negCertificate ax φ,
    leaf_orIntroGraph ax φ,
    leaf_qqAllDef ax φ,
    leaf_qqAndDef ax φ,
    leaf_qqExsDef ax φ,
    leaf_qqOrDef ax φ,
    leaf_qqVerumDef ax φ,
    leaf_scopedFormulaCertificate ax φ,
    leaf_scopedTermCertificate ax φ,
    leaf_shiftRuleGraph ax φ,
    leaf_verumIntroGraph ax φ,
    leaf_wkRuleGraph ax φ]

#print axioms concreteRow_exact
end TruthLib.RigidityFullReflection.SlotDictionary
