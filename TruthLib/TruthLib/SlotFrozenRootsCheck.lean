import TruthLib.SlotFrozenRoots
import TruthLib.SlotFrozenQuote
import TruthLib.SlotDictionarySourcesCheck

namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded.SlotDictionary ATPortableBounded.SlotDictionary.Frozen
open TruthLib.RigidityCompactLiteral TruthLib.RigidityFullReflection.SlotDictionary
open RigidityCompactStages

def vectorData (w : Fin k → ClosedSemiterm ℒₒᵣ n) : List T :=
  List.ofFn (tt Empty.elim ∘ w)

def freezeR : Macro k → R
  | .const f => .const (ff Empty.elim f)
  | .sigma => .sigma
  | .pi => .pi
  | .subst f v => .subst (freezeR f) (vectorData v)
  | .conj f g => .conj (freezeR f) (freezeR g)
  | .disj f g => .disj (freezeR f) (freezeR g)
  | .neg f => .neg (freezeR f)
  | .all f => .all (freezeR f)
  | .exs f => .exs (freezeR f)

theorem tuple_eq (w : Fin k → ClosedSemiterm ℒₒᵣ n) :
    tuple (vectorData w) = quoteVectorData w := by
  unfold vectorData quoteVectorData
  induction k with
  | zero => rfl
  | succ k h =>
    rw [List.ofFn_succ,tuple,vectorTree,quoteData,quoteData]
    exact congrArg Quotation.succ (congrArg₂ Quotation.pair (tt_quote (w 0)) (h (fun i => w i.succ)))

theorem freezeR_eq (m : Macro k) : (freezeR m).recipe = recipeData m := by
  induction m <;> simp only [freezeR,R.recipe,recipeData,ff_quote,tuple_eq, *]

theorem asTemplate_eq (t : CodeTree) :
    asTemplate (quoteData t) = templateData t.slotPlan := by
  induction t <;> simp only [CodeTree.slotPlan,templateData,quoteData,asTemplate, *]

noncomputable def target : Roots where
  minus := nativePAMinusList.map (ff Empty.elim)
  startS := ff Empty.elim compactPA.ch.sigma.val
  startP := ff Empty.elim compactPA.ch.pi.val
  templateS := ff id sigmaContext
  templateP := ff id piContext
  nth := ff Empty.elim nthDef.val
  numeral := ff Empty.elim numeralGraph.val
  len := ff Empty.elim lenDef.val
  prov := freezeR provM
  sub := freezeR substsGraphRecipe

attribute [local irreducible] compactPA sigmaContext piContext nthDef numeralGraph lenDef
  provM substsGraphRecipe nativePAMinusList

theorem targetSlot : target.slot = templateData ∘ slotLiteral := by
  funext x
  match x with
  | 0 | 1 | 2 | 3 | _ + 4 =>
    simp only [Roots.slot,target,ff_quote,asTemplate_eq,slotLiteral,Function.comp_apply,templateData]

theorem target_exact : target.sources = actualSources := by
  rw [Roots.sources,targetSlot]
  simp only [target,List.map_map,Function.comp_def,ff_quote,freezeR_eq,actualSources,
    compactStartTree,quoteData,slotSigmaPlan,slotPiPlan]
  exact congrArg₂ (fun s p => Sources.mk _ _ s p _ _) (ff_plan sigmaContext slotLiteral)
    (ff_plan piContext slotLiteral)

#print axioms freezeR_eq
#print axioms targetSlot
#print axioms target_exact
end TruthLib.RigidityFullReflection.Frozen
