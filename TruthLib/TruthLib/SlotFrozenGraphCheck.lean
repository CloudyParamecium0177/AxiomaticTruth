import TruthLib.SlotFrozenCheckBodyAtoms

namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded.SlotDictionary ATPortableBounded.SlotDictionary.Frozen
open TruthLib.RigidityCompactLiteral TruthLib.RigidityFullReflection.SlotDictionary
open ATPortableBounded.SlotDictionary.Frozen.Data
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

theorem tt_number (n k : ℕ) :
    tt Empty.elim (↑k : ClosedSemiterm ℒₒᵣ n) = number k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change tt Empty.elim ((Semiterm.Operator.numeral ℒₒᵣ (k+2)).operator
        (![] : Fin 0 → ClosedSemiterm ℒₒᵣ n)) = _
      rw [Semiterm.Operator.numeral_add_two,Semiterm.Operator.operator_comp]
      exact congrArg (fun a => T.add a .one) ih

#print axioms tt_number

private theorem f1 (a : ArithmeticSemisentence 1) (w : Fin 1 → ClosedSemiterm ℒₒᵣ n) :
    ff Empty.elim (a ⇜ w) = (ff Empty.elim a).applyList [tt Empty.elim (w 0)] :=
  ff_rew_closed Empty.elim (Rew.subst w) a

private theorem f2 (a : ArithmeticSemisentence 2) (w : Fin 2 → ClosedSemiterm ℒₒᵣ n) :
    ff Empty.elim (a ⇜ w) = (ff Empty.elim a).applyList [tt Empty.elim (w 0),tt Empty.elim (w 1)] :=
  ff_rew_closed Empty.elim (Rew.subst w) a

private theorem f3 (a : ArithmeticSemisentence 3) (w : Fin 3 → ClosedSemiterm ℒₒᵣ n) :
    ff Empty.elim (a ⇜ w) = (ff Empty.elim a).applyList
      [tt Empty.elim (w 0),tt Empty.elim (w 1),tt Empty.elim (w 2)] :=
  ff_rew_closed Empty.elim (Rew.subst w) a

private theorem ffAnd (a b : ArithmeticSemisentence n) :
    ff Empty.elim (a ⋏ b) = .conj (ff Empty.elim a) (ff Empty.elim b) := rfl

private theorem ffOr (a b : ArithmeticSemisentence n) :
    ff Empty.elim (a ⋎ b) = .disj (ff Empty.elim a) (ff Empty.elim b) := rfl

private theorem ffEx (a : ArithmeticSemisentence (n+1)) :
    ff Empty.elim (∃¹ a) = .exs (ff Empty.elim a) := rfl

private theorem ffExLt (a : ArithmeticSemisentence (n+1)) (t : ClosedSemiterm ℒₒᵣ n) :
    ff Empty.elim (a.bexsLT t) =
    .exs (.conj (.atom false true (.bv 0) (tt Empty.elim (Rew.bShift t))) (ff Empty.elim a)) := rfl

private theorem ffExLe (a : ArithmeticSemisentence (n+1)) (t : ClosedSemiterm ℒₒᵣ n) :
    ff Empty.elim (a.bexsLTSucc t) =
    .exs (.conj (.atom false true (.bv 0) (.add (tt Empty.elim (Rew.bShift t)) .one)) (ff Empty.elim a)) := rfl

attribute [local irreducible] pairDef

theorem checkedCompactGraph (a : CodeTree) :
    ff Empty.elim a.graph.val = compactGraph (quoteData a) := by
  induction a with
  | «lit» k =>
    exact congrArg (fun t => F.atom false false (.bv 0) t) (tt_number 1 k)
  | succ a ha =>
    simp only [CodeTree.graph, Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      ffExLt,ffAnd,f1,ha,quoteData,compactGraph]
    rfl
  | pair a b ha hb =>
    simp only [CodeTree.graph, Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      ffExLe,ffAnd,f1,f3,ha,hb,quoteData,compactGraph,checkedPair]
    rfl

#print axioms checkedCompactGraph

theorem checkedCompactList (l : List ArithmeticSentence) :
    ff Empty.elim (compactQuoteList l).val = compactList (l.map (ff Empty.elim)) := by
  induction l with
  | nil => rfl
  | cons a l h =>
    simp only [compactQuoteList, Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      ffOr,f1,quoteGraph,checkedCompactGraph,h,List.map_cons,compactList,ff_quote]
    rfl

#print axioms checkedCompactList


attribute [local irreducible] number w1509 w2692 w833
noncomputable def bodySource (z c : Nat) : ArithmeticSemisentence 2 :=
  “y k.
    ∃ a, !(substsGraph ℒₒᵣ) a ↑(z) k ∧
    ∃ s1, !(substsGraph ℒₒᵣ) s1 ↑(c) k ∧
    ∃ i1, !(impGraph ℒₒᵣ) i1 k s1 ∧
    ∃ qa1, !qqAllDef qa1 i1 ∧
    ∃ qak, !qqAllDef qak k ∧
    ∃ i2, !(impGraph ℒₒᵣ) i2 qa1 qak ∧
    !(impGraph ℒₒᵣ) y a i2”

theorem bodySource_checked (z c : Nat) :
    ff Empty.elim (bodySource z c) = bodyWith z c := by
  simp only [bodySource,ffEx,ffAnd,f3,f2,checkedSubF,checkedImpF,checkedAllF]
  rw [bodyWith,← tt_number 3 z, ← tt_number 4 c]
  rfl

#print axioms bodySource_checked

theorem checkedIndBody : ff Empty.elim indBodyValGraph.val = indBodyLit := by
  change ff Empty.elim (bodySource (substCode (‘0’ : ArithmeticSemiterm ℕ 0))
    (substCode (‘#0 + 1’ : ArithmeticSemiterm ℕ 1))) = _
  rw [checkedZeroCode,checkedSuccCode]
  exact bodySource_checked _ _

#print axioms checkedIndBody

end TruthLib.RigidityFullReflection.Frozen
