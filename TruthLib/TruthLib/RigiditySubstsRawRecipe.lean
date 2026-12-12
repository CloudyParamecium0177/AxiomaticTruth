import TruthLib.RigiditySubstsSignedCore

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private def macroImpQuote (a b : Macro k) : Macro k := .disj (.neg a) b

private noncomputable def sourceFixpoint : ArithmeticSemisentence 1 :=
  ((Substs.blueprint ℒₒᵣ).blueprint ℒₒᵣ).fixpointDef.val

private noncomputable def sourceUFormulaPos : ArithmeticSemisentence 1 :=
  (isUFormula ℒₒᵣ).sigma.val

private noncomputable def sourceUFormulaNeg : ArithmeticSemisentence 1 :=
  (isUFormula ℒₒᵣ).pi.val

private noncomputable abbrev nativeFixpointBlueprint :=
  (Substs.blueprint ℒₒᵣ).blueprint ℒₒᵣ

private noncomputable def fixpointCorePos : ArithmeticSemisentence 2 :=
  nativeFixpointBlueprint.core.sigma.val
private noncomputable def fixpointCoreNeg : ArithmeticSemisentence 2 :=
  nativeFixpointBlueprint.core.pi.val

attribute [local irreducible] fixpointCorePos fixpointCoreNeg

noncomputable def substsFixpointSuccRecipe : Macro 3 :=
  .all (macroImpQuote (.const “#0 < !!(Rew.bShift (‘(#0 + (#2 + 1))’ : ArithmeticSemiterm Empty 3))”)
    (.conj
      (macroImpQuote (.const “x u ih s. x ∈ u”)
        (.conj (.const “x u ih s. x ≤ s”) (.subst substsCorePositive (#0 :> #2 :> fun i : Fin 0 => #(BinderNotation.finSuccItr i 4)))))
      (macroImpQuote (.conj (.const “x u ih s. x ≤ s”) (.subst substsCoreNegative (#0 :> #2 :> fun i : Fin 0 => #(BinderNotation.finSuccItr i 4))))
        (.const “x u ih s. x ∈ u”))))

private def zeroRecipeDef : 𝚺ᴬ₁.Semisentence 1 := .mkSigma “z. z = 0”

noncomputable def substsFixpointCseqRecipe : Macro 1 :=
  .conj (.const “s. :Seq s”)
    (.conj (.const “s. ∃ z < s, !zeroRecipeDef z ⋯ ∧ 0 ∼[s] z”)
      (.all (macroImpQuote (.const “#0 < !!(Rew.bShift (‘(2 * #0)’ : ArithmeticSemiterm Empty 1))”)
        (macroImpQuote (.const “i s. ∃ l <⁺ 2 * s, !lhDef l s ∧ i + 1 < l”)
          (.all (macroImpQuote (.const “#0 < !!(Rew.bShift (#1 : ArithmeticSemiterm Empty 2))”)
            (macroImpQuote (.const “z i s. i ∼[s] z”)
              (.exs (.conj (.const “#0 < !!(Rew.bShift (#2 : ArithmeticSemiterm Empty 3))”)
                (.conj (.subst substsFixpointSuccRecipe (#0 :> #1 :> #2 :> fun i : Fin 0 => #(BinderNotation.finSuccItr i 4)))
                  (.const “u z i s. i + 1 ∼[s] u”)))))))))))

noncomputable def substsFixpointLimitRecipe : Macro 2 :=
  .exs (.conj (.subst substsFixpointCseqRecipe (#0 :> fun i : Fin 0 => #(BinderNotation.finSuccItr i 3))) (.const “s z u. u ∼[s] z”))

noncomputable def substsFixpointRecipe : Macro 1 :=
  .exs (.exs (.conj (.subst substsFixpointLimitRecipe (#0 :> #1 :> fun i : Fin 0 => #(BinderNotation.finSuccItr i 3))) (.const “L s x. x ∈ L”)))

theorem substsFixpointSuccRecipe_exact (s t : ArithmeticSemisentence 1) :
    substsFixpointSuccRecipe.eval s t = nativeFixpointBlueprint.succDef.val := by
  simp only [substsFixpointSuccRecipe, macroImpQuote,Macro.eval, substsCorePositive_exact,substsCoreNegative_exact,
    Fixpoint.Blueprint.succDef,Semiformula.ballLT,ball,Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  rfl

theorem substsFixpointCseqRecipe_exact (s t : ArithmeticSemisentence 1) :
    substsFixpointCseqRecipe.eval s t = nativeFixpointBlueprint.prBlueprint.cseqDef.val := by
  simp only [substsFixpointCseqRecipe,macroImpQuote,Macro.eval,substsFixpointSuccRecipe_exact,
    zeroRecipeDef,Fixpoint.Blueprint.prBlueprint,PR.Blueprint.cseqDef,Semiformula.ballLT,Semiformula.bexsLT,
    bexs,ball,Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  rfl

theorem substsFixpointLimitRecipe_exact (s t : ArithmeticSemisentence 1) :
    substsFixpointLimitRecipe.eval s t = nativeFixpointBlueprint.limSeqDef.val := by
  simp only [substsFixpointLimitRecipe,Macro.eval,substsFixpointCseqRecipe_exact,
    Fixpoint.Blueprint.limSeqDef,PR.Blueprint.resultDef,Bounding.HierarchySymbol.Semiformula.val_mkSigma]

theorem substsFixpointRecipe_exact (s t : ArithmeticSemisentence 1) :
    substsFixpointRecipe.eval s t = sourceFixpoint := by
  simp only [substsFixpointRecipe,Macro.eval,substsFixpointLimitRecipe_exact,sourceFixpoint,
    Fixpoint.Blueprint.fixpointDef,Bounding.HierarchySymbol.Semiformula.val_mkSigma]

attribute [local irreducible] sourceFixpoint sourceUFormulaPos sourceUFormulaNeg

/-- The exact native graph wrapper is emitted as constructor and
substitution nodes, not by first assembling its giant formula tree. -/
noncomputable def substsGraphRecipeBody : Macro 3 :=
  .exs (.conj
    (.subst (.const pair₃Def.val) ![#0,#1,#2,#3])
    (.subst substsFixpointRecipe ![#0]))

noncomputable def substsGraphRecipe : Macro 3 :=
  .conj
    (macroImpQuote (.subst (.const sourceUFormulaNeg) ![#2])
      (.subst substsGraphRecipeBody ![#1,#2,#0]))
    (macroImpQuote (.neg (.subst (.const sourceUFormulaPos) ![#2]))
      (.const “y param p. y = 0”))

private theorem substsGraphRecipeBody_exact (s t : ArithmeticSemisentence 1) :
    substsGraphRecipeBody.eval s t = ((Substs.blueprint ℒₒᵣ).graph ℒₒᵣ).val := by
  simp only [substsGraphRecipeBody,Macro.eval,UformulaRec1.Blueprint.graph,substsFixpointRecipe_exact,sourceFixpoint,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma]

theorem substsGraphRecipe_exact (s t : ArithmeticSemisentence 1) :
    substsGraphRecipe.eval s t = (substsGraph ℒₒᵣ).val := by
  simp only [substsGraphRecipe,macroImpQuote,Macro.eval,substsGraphRecipeBody_exact,
    substsGraph,UformulaRec1.Blueprint.result,sourceUFormulaPos,sourceUFormulaNeg,Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  rfl

theorem substsGraphRecipe_raw (s t : ArithmeticSemisentence 1) :
    substsGraphRecipe.raw (⌜s⌝ : ℕ) ⌜t⌝ = (⌜(substsGraph ℒₒᵣ).val⌝ : ℕ) := by
  rw [Macro.quote_eq,substsGraphRecipe_exact]

#print axioms substsGraphRecipe_raw
end TruthLib.RigidityFullReflection
