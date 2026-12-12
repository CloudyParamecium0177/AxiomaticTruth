import TruthLib.EAPaperTheorem4

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

#check @TruthLib.EAPaperTheorem4.theorem4_EA
#check @TruthLib.EAPaperTheorem4.ct_defines_typedCS
#check @TruthLib.EAPaperTheorem4.cs_defines_rawCT
#print axioms TruthLib.EAPaperTheorem4.theorem4_EA
#print axioms TruthLib.EAPaperTheorem4.cs_defines_rawCT
#print axioms TruthLib.EAPaperTheorem4.ct_defines_typedCS
#print axioms TruthLib.EAPaperTruthRead.arithmeticClosing
#print axioms TruthLib.EAPaperTruthDisquotation.fixed_disquotation
#print axioms TruthLib.EAPaperNumeralClosureComplete.exactNumeralLaws
#print axioms TruthLib.EAClosingQuantifierDense.replace_semi
#print axioms TruthLib.EAPaperInstanceGraph.Jterm_closed_F
#print axioms TruthLib.EAPaperInstanceGraph.Jnum_closed_F
#print axioms TruthLib.EAPaperLanguage.lower_eval
#print axioms TruthLib.EAPaperPredicateReadout.paperSatisfaction_typed

section
variable (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]
example : True := by
  fail_if_success
    have h : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := inferInstance
  fail_if_success
    have h : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
  let _ := TruthLib.EAPaperTheorem4.theorem4_EA (V := V) true
  let _ := TruthLib.EAPaperTheorem4.theorem4_EA (V := V) false
  trivial
end
