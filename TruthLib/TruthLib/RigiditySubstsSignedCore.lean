import TruthLib.RigidityCompactMacro

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSimpArgs false
private noncomputable abbrev β := Substs.blueprint ℒₒᵣ
private abbrev L := ℒₒᵣ

noncomputable def substsCorePositiveBranch0 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ k < p, ∃ R < p, ∃ v < p, !qqRelDef p k R v ∧ !β.rel y param k R v)”

noncomputable def substsCorePositiveBranch1 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ k < p, ∃ R < p, ∃ v < p, !qqNRelDef p k R v ∧ !β.nrel y param k R v)”

noncomputable def substsCorePositiveBranch2 : ArithmeticSemisentence 5 :=
  “y p param pr C. (!qqVerumDef p ∧ !β.verum y param)”

noncomputable def substsCorePositiveBranch3 : ArithmeticSemisentence 5 :=
  “y p param pr C. (!qqFalsumDef p ∧ !β.falsum y param)”

noncomputable def substsCorePositiveBranch4 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      :⟪param, p₁, y₁⟫:∈ C ∧ :⟪param, p₂, y₂⟫:∈ C ∧ !qqAndDef p p₁ p₂ ∧ !β.and y param p₁ p₂ y₁ y₂)”

noncomputable def substsCorePositiveBranch5 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      :⟪param, p₁, y₁⟫:∈ C ∧ :⟪param, p₂, y₂⟫:∈ C ∧ !qqOrDef p p₁ p₂ ∧ !β.or y param p₁ p₂ y₁ y₂)”

noncomputable def substsCorePositiveBranch6 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ p₁ < p, ∃ n, !β.allSize n param p₁ ∧ ∃ rv, !repeatVecDef rv C n ∧ ∃ ys <⁺ rv,
      (!lenDef n ys ∧ ∀ i < n, ∃ yi, !nthDef yi ys i ∧
        ∃ param', !β.allChanges param' param i ∧ :⟪param', p₁, yi⟫:∈ C) ∧
      !qqAllDef p p₁ ∧ !β.all y param p₁ ys)”

noncomputable def substsCorePositiveBranch7 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ p₁ < p, ∃ n, !β.exsSize n param p₁ ∧ ∃ rv, !repeatVecDef rv C n ∧ ∃ ys <⁺ rv,
      (!lenDef n ys ∧ ∀ i < n, ∃ yi, !nthDef yi ys i ∧
        ∃ param', !β.exsChanges param' param i ∧ :⟪param', p₁, yi⟫:∈ C) ∧
      !qqExsDef p p₁ ∧ !β.exs y param p₁ ys)”

noncomputable def substsCorePositive : Macro 2 :=
  .exs (.conj (.const “param pr C. #0 < !!(Rew.bShift (‘(#0 + 1)’ : ArithmeticSemiterm Empty 2))”)
   (.exs (.conj (.const “p param pr C. #0 < !!(Rew.bShift (‘(#1 + 1)’ : ArithmeticSemiterm Empty 3))”)
    (.exs (.conj (.const “y p param pr C. #0 < !!(Rew.bShift (‘(#2 + 1)’ : ArithmeticSemiterm Empty 4))”)
     (.conj (.const “y p param pr C. !pair₃Def pr param p y”)
      (.conj (.subst (.const (isUFormula ℒₒᵣ).sigma.val) ![#1]) (.disj (.const substsCorePositiveBranch0)
    (.disj (.const substsCorePositiveBranch1)
    (.disj (.const substsCorePositiveBranch2)
    (.disj (.const substsCorePositiveBranch3)
    (.disj (.const substsCorePositiveBranch4)
    (.disj (.const substsCorePositiveBranch5)
    (.disj (.const substsCorePositiveBranch6)
    (.const substsCorePositiveBranch7)))))))))))))))

theorem substsCorePositive_exact (s t : ArithmeticSemisentence 1) :
    substsCorePositive.eval s t = (β.blueprint L).core.sigma.val := by
  simp only [substsCorePositive, substsCorePositiveBranch0,substsCorePositiveBranch1,substsCorePositiveBranch2,substsCorePositiveBranch3,substsCorePositiveBranch4,substsCorePositiveBranch5,substsCorePositiveBranch6,substsCorePositiveBranch7,Macro.eval,UformulaRec1.Blueprint.blueprint,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma,Bounding.HierarchySymbol.Semiformula.val_mkPi,
    Semiformula.bexsLTSucc,Semiformula.bexsLT,bexs]
  rfl

#print axioms substsCorePositive_exact

noncomputable def substsCoreNegativeBranch0 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ k < p, ∃ R < p, ∃ v < p, !qqRelDef p k R v ∧ !β.rel.graphDelta.pi.val y param k R v)”

noncomputable def substsCoreNegativeBranch1 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ k < p, ∃ R < p, ∃ v < p, !qqNRelDef p k R v ∧ !β.nrel.graphDelta.pi.val y param k R v)”

noncomputable def substsCoreNegativeBranch2 : ArithmeticSemisentence 5 :=
  “y p param pr C. (!qqVerumDef p ∧ !β.verum.graphDelta.pi.val y param)”

noncomputable def substsCoreNegativeBranch3 : ArithmeticSemisentence 5 :=
  “y p param pr C. (!qqFalsumDef p ∧ !β.falsum.graphDelta.pi.val y param)”

noncomputable def substsCoreNegativeBranch4 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      :⟪param, p₁, y₁⟫:∈ C ∧ :⟪param, p₂, y₂⟫:∈ C ∧ !qqAndDef p p₁ p₂ ∧ !β.and.graphDelta.pi.val y
        param p₁ p₂ y₁ y₂)”

noncomputable def substsCoreNegativeBranch5 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ p₁ < p, ∃ p₂ < p, ∃ y₁ < C, ∃ y₂ < C,
      :⟪param, p₁, y₁⟫:∈ C ∧ :⟪param, p₂, y₂⟫:∈ C ∧ !qqOrDef p p₁ p₂ ∧ !β.or.graphDelta.pi.val y
        param p₁ p₂ y₁ y₂)”

noncomputable def substsCoreNegativeBranch6 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ p₁ < p, ∀ n, !β.allSize n param p₁ → ∀ rv, !repeatVecDef rv C n → ∃ ys <⁺ rv,
      ((∀ l, !lenDef l ys → n = l) ∧ ∀ i < n, ∀ yi, !nthDef yi ys i →
        ∀ param', !β.allChanges param' param i → :⟪param', p₁, yi⟫:∈ C) ∧
      !qqAllDef p p₁ ∧ !β.all.graphDelta.pi.val y param p₁ ys)”

noncomputable def substsCoreNegativeBranch7 : ArithmeticSemisentence 5 :=
  “y p param pr C. (∃ p₁ < p, ∀ n, !β.exsSize n param p₁ → ∀ rv, !repeatVecDef rv C n → ∃ ys <⁺ rv,
      ((∀ l, !lenDef l ys → n = l) ∧ ∀ i < n, ∀ yi, !nthDef yi ys i →
        ∀ param', !β.exsChanges param' param i → :⟪param', p₁, yi⟫:∈ C) ∧
      !qqExsDef p p₁ ∧ !β.exs.graphDelta.pi.val y param p₁ ys)”

noncomputable def substsCoreNegative : Macro 2 :=
  .exs (.conj (.const “param pr C. #0 < !!(Rew.bShift (‘(#0 + 1)’ : ArithmeticSemiterm Empty 2))”)
   (.exs (.conj (.const “p param pr C. #0 < !!(Rew.bShift (‘(#1 + 1)’ : ArithmeticSemiterm Empty 3))”)
    (.exs (.conj (.const “y p param pr C. #0 < !!(Rew.bShift (‘(#2 + 1)’ : ArithmeticSemiterm Empty 4))”)
     (.conj (.const “y p param pr C. !pair₃Def pr param p y”)
      (.conj (.subst (.const (isUFormula ℒₒᵣ).pi.val) ![#1]) (.disj (.const substsCoreNegativeBranch0)
    (.disj (.const substsCoreNegativeBranch1)
    (.disj (.const substsCoreNegativeBranch2)
    (.disj (.const substsCoreNegativeBranch3)
    (.disj (.const substsCoreNegativeBranch4)
    (.disj (.const substsCoreNegativeBranch5)
    (.disj (.const substsCoreNegativeBranch6)
    (.const substsCoreNegativeBranch7)))))))))))))))

theorem substsCoreNegative_exact (s t : ArithmeticSemisentence 1) :
    substsCoreNegative.eval s t = (β.blueprint L).core.pi.val := by
  simp only [substsCoreNegative, substsCoreNegativeBranch0,substsCoreNegativeBranch1,substsCoreNegativeBranch2,substsCoreNegativeBranch3,substsCoreNegativeBranch4,substsCoreNegativeBranch5,substsCoreNegativeBranch6,substsCoreNegativeBranch7,Macro.eval,UformulaRec1.Blueprint.blueprint,
    Bounding.HierarchySymbol.Semiformula.val_mkSigma,Bounding.HierarchySymbol.Semiformula.val_mkPi,
    Semiformula.bexsLTSucc,Semiformula.bexsLT,bexs]
  rfl

#print axioms substsCoreNegative_exact

end TruthLib.RigidityFullReflection
