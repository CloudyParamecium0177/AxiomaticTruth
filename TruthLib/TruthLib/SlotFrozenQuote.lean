import TruthLib.SlotFrozenCheck
import TruthLib.SlotDictionaryLiteralCheck

namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open ATPortableBounded.SlotDictionary ATPortableBounded.SlotDictionary.Frozen
open TruthLib.RigidityCompactLiteral TruthLib.RigidityFullReflection.SlotDictionary

private def tagQ (n : Nat) (a : Quotation) := Quotation.succ (.pair (.lit n) a)
private def binQ (n : Nat) (a b : Quotation) := tagQ n (.pair a b)
private def atomQ (r k : Nat) (a b : Quotation) :=
  tagQ r (.pair (.lit 2) (.pair (.lit k) (.succ (.pair a (.succ (.pair b (.lit 0)))))))

theorem tt_quote (a : ClosedSemiterm ℒₒᵣ n) :
    (tt Empty.elim a).quote = quoteData (termTree a) := by
  induction a with
  | bvar i => rfl
  | fvar x => exact x.elim
  | func f w ih =>
    cases f
    · rfl
    · rfl
    · exact congrArg₂ (atomQ 2 0) (ih 0) (ih 1)
    · exact congrArg₂ (atomQ 2 1) (ih 0) (ih 1)

theorem ff_quote (a : ArithmeticSemisentence n) :
    (ff Empty.elim a).quote = quoteData (formulaTree a) := by
  induction a with
  | verum | falsum => rfl
  | rel r v =>
    cases r
    · exact congrArg₂ (atomQ 0 0) (tt_quote (v 0)) (tt_quote (v 1))
    · exact congrArg₂ (atomQ 0 1) (tt_quote (v 0)) (tt_quote (v 1))
  | nrel r v =>
    cases r
    · exact congrArg₂ (atomQ 1 0) (tt_quote (v 0)) (tt_quote (v 1))
    · exact congrArg₂ (atomQ 1 1) (tt_quote (v 0)) (tt_quote (v 1))
  | and a b ha hb => exact congrArg₂ (binQ 4) ha hb
  | or a b ha hb => exact congrArg₂ (binQ 5) ha hb
  | all a ha => exact congrArg (tagQ 6) ha
  | exs a ha => exact congrArg (tagQ 7) ha

private def tagP (n : Nat) (a : Template) := Template.succ (.pair (.lit n) a)
private def binP (n : Nat) (a b : Template) := tagP n (.pair a b)
private def atomP (r k : Nat) (a b : Template) :=
  tagP r (.pair (.lit 2) (.pair (.lit k) (.succ (.pair a (.succ (.pair b (.lit 0)))))))

theorem tt_plan (a : ArithmeticSemiterm Nat n) (h : Nat → SlotPlan) :
    (tt id a).plan (templateData ∘ h) = templateData (slotTermContext h a) := by
  induction a with
  | bvar i => rfl
  | fvar x => rfl
  | func f w ih =>
    cases f
    · rfl
    · rfl
    · exact congrArg₂ (atomP 2 0) (ih 0) (ih 1)
    · exact congrArg₂ (atomP 2 1) (ih 0) (ih 1)

theorem ff_plan (a : ArithmeticSemiformula Nat n) (h : Nat → SlotPlan) :
    (ff id a).plan (templateData ∘ h) = templateData (slotFormulaContext h a) := by
  induction a with
  | verum | falsum => rfl
  | rel r v =>
    cases r
    · exact congrArg₂ (atomP 0 0) (tt_plan (v 0) h) (tt_plan (v 1) h)
    · exact congrArg₂ (atomP 0 1) (tt_plan (v 0) h) (tt_plan (v 1) h)
  | nrel r v =>
    cases r
    · exact congrArg₂ (atomP 1 0) (tt_plan (v 0) h) (tt_plan (v 1) h)
    · exact congrArg₂ (atomP 1 1) (tt_plan (v 0) h) (tt_plan (v 1) h)
  | and a b ha hb => exact congrArg₂ (binP 4) ha hb
  | or a b ha hb => exact congrArg₂ (binP 5) ha hb
  | all a ha => exact congrArg (tagP 6) ha
  | exs a ha => exact congrArg (tagP 7) ha

#print axioms ff_quote
#print axioms ff_plan
end TruthLib.RigidityFullReflection.Frozen
