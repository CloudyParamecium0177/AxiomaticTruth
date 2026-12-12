import TruthLib.SlotDictionaryAuxCheck
import TruthLib.SlotDictionaryLiteral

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

def quoteData : CodeTree → Quotation
  | .lit k => .lit k
  | .succ a => .succ (quoteData a)
  | .pair a b => .pair (quoteData a) (quoteData b)

def quoteVectorData (v : Fin k → ClosedSemiterm ℒₒᵣ n) : Quotation :=
  quoteData (vectorTree (termTree ∘ v))

def recipeData : Macro k → Recipe
  | .const f => .const (quoteData (formulaTree f))
  | .sigma => .sigma
  | .pi => .pi
  | .subst f v => .subst (recipeData f) (quoteVectorData v)
  | .conj f g => .conj (recipeData f) (recipeData g)
  | .disj f g => .disj (recipeData f) (recipeData g)
  | .neg f => .neg (recipeData f)
  | .all f => .all (recipeData f)
  | .exs f => .exs (recipeData f)

def templateData : SlotPlan → Template
  | .fourth => .fourth
  | .lit k => .lit k
  | .succ a => .succ (templateData a)
  | .pair a b => .pair (templateData a) (templateData b)
  | .numeralCode a => .numeralCode (templateData a)

attribute [local irreducible] dsubstCertificate dnegCertificate dnativeNumeralCertificate
  substCertificate negCertificate nativeNumeralCertificate

theorem quoteData_exact (t : CodeTree) (x : V) :
    (quoteData t).graph.holds ![x] ↔ V ⊧/![x] t.graph.val := by
  induction t generalizing x with
  | «lit» k =>
    simp [quoteData,Quotation.graph,CodeTree.graph,MacroFormula.holds,ATPortableBounded.Formula.holds,
      ATPortableBounded.Term.val,dnat_val,numeral_eq_natCast]
  | succ a ih =>
    simp [quoteData,Quotation.graph,CodeTree.graph,MacroFormula.holds,ATPortableBounded.Term.val,
      ATPortableBounded.Formula.holds,call1_eval,push,ih,Semiformula.Evalb]
    all_goals rfl
  | pair a b ha hb =>
    simp [quoteData,Quotation.graph,CodeTree.graph,MacroFormula.holds,ATPortableBounded.Term.val,
      call1_eval,call3_eval,push,ha,hb,dpairDef_exact,Semiformula.Evalb,← le_iff_lt_succ]

#print axioms quoteData_exact

theorem quoteList_exact (xs : List ArithmeticSentence) (x : V) :
    (quoteList (xs.map (fun a => quoteData (formulaTree a)))).holds ![x] ↔
       V ⊧/![x] (compactQuoteList xs).val := by
  induction xs with
  | nil => simp [quoteList,compactQuoteList,MacroFormula.holds,ATPortableBounded.Formula.holds]
  | cons t ts ih => simp [quoteList,compactQuoteList,rowOr_eval,quoteData_exact,ih,quoteGraph,Semiformula.Evalb]

#print axioms quoteList_exact

theorem recipeData_exact (t : Macro k) (K z s p : V) :
    (recipeData t).graph.holds ![K,z,s,p] ↔ V ⊧/![K,z,s,p] t.compactBoundedGraph.val := by
  induction t generalizing z <;>
    simp [*,recipeData,Recipe.graph,Macro.compactBoundedGraph,MacroFormula.holds,ATPortableBounded.Term.val,
      ATPortableBounded.Formula.holds,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,push,
      dqqAndDef_exact,dqqOrDef_exact,dqqAllDef_exact,dqqExsDef_exact,dnegCertificate_exact,
      dsubstCertificate_exact,quoteVectorData,quoteVectorGraph,quoteGraph,quoteData_exact,Semiformula.Evalb,
      Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def,Matrix.empty_eq]

#print axioms recipeData_exact

attribute [local irreducible] substsGraphRecipe

theorem fourthSeed_exact (K z : V) :
    (fourthSeed (recipeData substsGraphRecipe)).holds ![K,z] ↔
      V ⊧/![K,z] substsGraphCodeBounded.val := by
  simp [fourthSeed,substsGraphCodeBounded,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call4_eval,push,dqqVerumDef_exact,recipeData_exact,quoteGraph_exact,Semiformula.Evalb,
    Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def,Matrix.empty_eq]
  all_goals rfl

#print axioms fourthSeed_exact

end TruthLib.RigidityFullReflection.SlotDictionary
