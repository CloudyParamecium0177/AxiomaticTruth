import TruthLib.SlotDictionaryLiteralData

namespace TruthLib.RigidityFullReflection.SlotDictionary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 550000
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
open TruthLib.RigidityCompactLiteral RigidityCompactStages

attribute [local irreducible] dnativeNumeralCertificate nativeNumeralCertificate substsGraphRecipe
attribute [local irreducible] substsGraphCodeBounded fourthSeed

private theorem fourthCode_eval (r : Recipe) (K y : V) :
    (fourthCode r).holds ![K,y] ↔
      ∃ q < K, ∃ C < K, (fourthSeed r).holds ![K,q] ∧
        V ⊧/![C,q,y] nativeNumeralCertificate.val := by
  simp [fourthCode, MacroFormula.holds, ATPortableBounded.Term.val,
    call2_eval,call3_eval,push,dnativeNumeralCertificate_exact]

private theorem fourthCode_source (K y : V) :
    (V ⊧/![K,y] substsGraphNumeralCodeBounded.val) ↔
      ∃ q < K, ∃ C < K, (V ⊧/![K,q] substsGraphCodeBounded.val) ∧
        V ⊧/![C,q,y] nativeNumeralCertificate.val := by
  simp [substsGraphNumeralCodeBounded,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]

theorem fourthCode_exact (K y : V) :
    (fourthCode (recipeData substsGraphRecipe)).holds ![K,y] ↔
      V ⊧/![K,y] substsGraphNumeralCodeBounded.val := by
  rw [fourthCode_eval,fourthCode_source]
  simp only [fourthSeed_exact]

#print axioms fourthCode_exact

private theorem template_aux (r : Recipe)
    (hr : ∀ K y : V, (fourthCode r).holds ![K,y] ↔ V ⊧/![K,y] substsGraphNumeralCodeBounded.val)
    (t : SlotPlan) (K x : V) :
    (Template.graph r (templateData t)).holds ![K,x] ↔ V ⊧/![K,x] t.graph.val := by
  induction t generalizing x with
  | fourth => exact hr K x
  | «lit» k => simp [templateData,Template.graph,SlotPlan.graph,MacroFormula.holds,
      ATPortableBounded.Term.val,ATPortableBounded.Formula.holds,dnat_val,numeral_eq_natCast]
  | succ a ih =>
    simp [templateData,Template.graph,SlotPlan.graph,MacroFormula.holds,ATPortableBounded.Term.val,
      ATPortableBounded.Formula.holds,call2_eval,push,ih,Semiformula.Evalb,
      Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
    all_goals rfl
  | pair a b ha hb =>
    simp [templateData,Template.graph,SlotPlan.graph,MacroFormula.holds,ATPortableBounded.Term.val,
      call2_eval,call3_eval,push,ha,hb,dpairDef_exact,Semiformula.Evalb,
      Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
  | numeralCode a ih =>
    simp [templateData,Template.graph,SlotPlan.graph,MacroFormula.holds,ATPortableBounded.Term.val,
      call2_eval,call3_eval,push,ih,dnativeNumeralCertificate_exact,Semiformula.Evalb,
      Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

theorem templateData_exact (t : SlotPlan) (K x : V) :
    (Template.graph (recipeData substsGraphRecipe) (templateData t)).holds ![K,x] ↔
      V ⊧/![K,x] t.graph.val :=
  template_aux (recipeData substsGraphRecipe) fourthCode_exact t K x

#print axioms templateData_exact
end TruthLib.RigidityFullReflection.SlotDictionary
