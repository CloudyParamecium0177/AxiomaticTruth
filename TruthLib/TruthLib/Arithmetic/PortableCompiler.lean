import Foundation.FirstOrder.Arithmetic.Basic.Hierarchy
import TruthLib.PortableBoundedSyntax

/-! Compile a bounded arithmetic semisentence into a standard portable tree.
The output of the partial compiler is correct in every ordered-ring structure. -/

namespace TruthLib.Arithmetic.PortableCompiler
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open ATPortableBounded

def termOf : ClosedSemiterm ℒₒᵣ n → Term n
  | .bvar i => .var i
  | .fvar x => x.elim
  | .func Language.ORing.Func.zero _ => .zero
  | .func Language.ORing.Func.one _ => .one
  | .func Language.ORing.Func.add v => .add (termOf (v 0)) (termOf (v 1))
  | .func Language.ORing.Func.mul v => .mul (termOf (v 0)) (termOf (v 1))

theorem termOf_correct {M : Type} [ORingStructure M] (t : ClosedSemiterm ℒₒᵣ n)
    (e : Fin n → M) : (termOf t).val e = t.valb e := by
  induction t with
  | bvar x => rfl
  | fvar x => cases x
  | func f v ih =>
    cases f <;> simp [termOf, Term.val, ih] <;> rfl

def lowerTerm : Term (n+1) → Option (Term n)
  | .var i => Fin.cases none (some ∘ Term.var) i
  | .zero => some .zero
  | .one => some .one
  | .add a b => return .add (← lowerTerm a) (← lowerTerm b)
  | .mul a b => return .mul (← lowerTerm a) (← lowerTerm b)

theorem lowerTerm_shift (t : ClosedSemiterm ℒₒᵣ n) :
    lowerTerm (termOf (Rew.bShift t)) = some (termOf t) := by
  induction t with
  | bvar i => rfl
  | fvar x => cases x
  | func f v ih =>
    cases f <;> simp [termOf, lowerTerm, ih, Rew.func]

private def readBound (v : Fin 2 → ClosedSemiterm ℒₒᵣ (n+1)) : Option (Term n) :=
  match v 0 with
  | .bvar i => if i = 0 then lowerTerm (termOf (v 1)) else none
  | _ => none

private theorem readBound_exact (t : ClosedSemiterm ℒₒᵣ n) :
    readBound ![#0,Rew.bShift t] = some (termOf t) := by
  simp [readBound, lowerTerm_shift]

def portableOf : ArithmeticSemisentence n → Option (Formula n)
  | .verum => some (.eq .zero .zero)
  | .falsum => some (.neg (.eq .zero .zero))
  | .rel Language.ORing.Rel.eq v => some (.eq (termOf (v 0)) (termOf (v 1)))
  | .nrel Language.ORing.Rel.eq v => some (.neg (.eq (termOf (v 0)) (termOf (v 1))))
  | .rel Language.ORing.Rel.lt v => some (.less (termOf (v 0)) (termOf (v 1)))
  | .nrel Language.ORing.Rel.lt v => some (.neg (.less (termOf (v 0)) (termOf (v 1))))
  | .and a b => return .conj (← portableOf a) (← portableOf b)
  | .or a b => return .neg (.conj (.neg (← portableOf a)) (.neg (← portableOf b)))
  | .all (.or (.nrel Language.ORing.Rel.lt v) p) =>
      return .neg (.exLt (← readBound v) (.neg (← portableOf p)))
  | .exs (.and (.rel Language.ORing.Rel.lt v) p) =>
      return .exLt (← readBound v) (← portableOf p)
  | .all _ | .exs _ => none
termination_by φ => φ.complexity
decreasing_by all_goals simp [Semiformula.complexity, Nat.lt_succ_iff]

private theorem portableOf_ball (t : ClosedSemiterm ℒₒᵣ n) (p : ArithmeticSemisentence (n+1)) :
    portableOf (Semiformula.ballLT t p) =
      (portableOf p).map (fun a => .neg (.exLt (termOf t) (.neg a))) := by
  change portableOf (.all (.or (.nrel Language.ORing.Rel.lt ![#0,Rew.bShift t]) p)) = _
  rw [portableOf.eq_9, readBound_exact]
  cases portableOf p <;> rfl

private theorem portableOf_bexs (t : ClosedSemiterm ℒₒᵣ n) (p : ArithmeticSemisentence (n+1)) :
    portableOf (Semiformula.bexsLT t p) = (portableOf p).map (.exLt (termOf t)) := by
  change portableOf (.exs (.and (.rel Language.ORing.Rel.lt ![#0,Rew.bShift t]) p)) = _
  rw [portableOf.eq_10, readBound_exact]
  cases portableOf p <;> rfl

private theorem portableEvalCons {M : Type} {n : Nat} (x : M) (e : Fin n → M) :
    (Fin.cases x e : Fin (n+1) → M) = x :> e := by
  funext i
  cases i using Fin.cases <;> rfl

theorem portableOf_exact {n : Nat} {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Closure φ) :
    ∃ f : Formula n, portableOf φ = some f ∧
       ∀ (M : Type) [ORingStructure M] (e : Fin n → M), f.holds e ↔ M ⊧/e φ := by
  apply Bounding.Closure.arithmetic_induction (ξ := Empty) (P := fun n φ =>
    ∃ f : Formula n, portableOf φ = some f ∧
      ∀ (M : Type) [ORingStructure M] (e : Fin n → M), f.holds e ↔ M ⊧/e φ) _ _ _ _ _ _ _ _ _ _ _ _ hφ
  · intro n; exact ⟨.eq .zero .zero,portableOf.eq_1,by intro M _ e; simp [Formula.holds,Term.val]⟩
  · intro n; exact ⟨.neg (.eq .zero .zero),portableOf.eq_2,by intro M _ e; simp [Formula.holds,Term.val]⟩
  · intro n t u; refine ⟨.eq (termOf t) (termOf u),?_,?_⟩
    · change portableOf (.rel Language.ORing.Rel.eq ![t,u]) = _
      rw [portableOf.eq_3]
      rfl
    · intro M _ e; simp [Formula.holds,termOf_correct,Semiformula.eval_rel]
  · intro n t u; refine ⟨.neg (.eq (termOf t) (termOf u)),?_,?_⟩
    · change portableOf (.nrel Language.ORing.Rel.eq ![t,u]) = _
      rw [portableOf.eq_4]
      rfl
    · intro M _ e; simp [Formula.holds,termOf_correct,Semiformula.eval_nrel]
  · intro n t u; refine ⟨.less (termOf t) (termOf u),?_,?_⟩
    · change portableOf (.rel Language.ORing.Rel.lt ![t,u]) = _
      rw [portableOf.eq_5]
      rfl
    · intro M _ e; simp [Formula.holds,termOf_correct,Semiformula.eval_rel]
  · intro n t u; refine ⟨.neg (.less (termOf t) (termOf u)),?_,?_⟩
    · change portableOf (.nrel Language.ORing.Rel.lt ![t,u]) = _
      rw [portableOf.eq_6]
      rfl
    · intro M _ e; simp [Formula.holds,termOf_correct,Semiformula.eval_nrel]
  · rintro n t u _ _ ⟨p,ep,hp⟩ ⟨q,eq,hq⟩
    exact ⟨.conj p q,by change portableOf (.and t u) = _; rw [portableOf.eq_7,ep,eq]; rfl,by intro M _ e; simp [Formula.holds,hp,hq]⟩
  · rintro n t u _ _ ⟨p,ep,hp⟩ ⟨q,eq,hq⟩
    exact ⟨.neg (.conj (.neg p) (.neg q)),by change portableOf (.or t u) = _; rw [portableOf.eq_8,ep,eq]; rfl,by
      intro M _ e
      classical
      by_cases h : M ⊧/e t <;> simp [Formula.holds,hp,hq,h]⟩
  · rintro n t u _ ⟨p,ep,hp⟩
    exact ⟨.neg (.exLt (termOf t) (.neg p)),by change portableOf (Semiformula.ballLT t u) = _; rw [portableOf_ball,ep]; rfl,by
      intro M _ e
      classical
      simp [Formula.holds,termOf_correct,portableEvalCons,hp,
        Semiformula.Evalb,FirstOrder.Semiterm.valb]⟩
  · rintro n t u _ ⟨p,ep,hp⟩
    exact ⟨.exLt (termOf t) p,by change portableOf (Semiformula.bexsLT t u) = _; rw [portableOf_bexs,ep]; rfl,by
      intro M _ e
      simp [Formula.holds,termOf_correct,portableEvalCons,hp,
        Semiformula.Evalb,FirstOrder.Semiterm.valb]⟩

end TruthLib.Arithmetic.PortableCompiler
