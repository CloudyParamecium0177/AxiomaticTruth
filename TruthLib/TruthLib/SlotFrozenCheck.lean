import TruthLib.SlotFrozenSyntax
import TruthLib.RigiditySlotRowSpecialized

namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open ATPortableBounded.SlotDictionary ATPortableBounded.SlotDictionary.Frozen

def tt (e : ξ → Nat) : ArithmeticSemiterm ξ n → T
  | .bvar i => .bv i
  | .fvar x => .fv (e x)
  | .func Language.ORing.Func.zero _ => .zero
  | .func Language.ORing.Func.one _ => .one
  | .func Language.ORing.Func.add v => .add (tt e (v 0)) (tt e (v 1))
  | .func Language.ORing.Func.mul v => .mul (tt e (v 0)) (tt e (v 1))

def ff (e : ξ → Nat) : ArithmeticSemiformula ξ n → F
  | .verum => .top
  | .falsum => .bot
  | .rel Language.ORing.Rel.eq v => .atom false false (tt e (v 0)) (tt e (v 1))
  | .rel Language.ORing.Rel.lt v => .atom false true (tt e (v 0)) (tt e (v 1))
  | .nrel Language.ORing.Rel.eq v => .atom true false (tt e (v 0)) (tt e (v 1))
  | .nrel Language.ORing.Rel.lt v => .atom true true (tt e (v 0)) (tt e (v 1))
  | .and a b => .conj (ff e a) (ff e b)
  | .or a b => .disj (ff e a) (ff e b)
  | .all a => .all (ff e a)
  | .exs a => .exs (ff e a)

variable {ξ ζ : Type} {e : ξ → Nat} {d : ζ → Nat} {n m : Nat}

structure Match (ω : Rew ℒₒᵣ ξ n ζ m) (e : ξ → Nat) (d : ζ → Nat) (v : Nat → T) : Prop where
  bv : ∀ i : Fin n, tt d (ω (.bvar i)) = v i
  fv : ∀ x : ξ, tt d (ω (.fvar x)) = .fv (e x)

theorem Match.term {ω : Rew ℒₒᵣ ξ n ζ m} {v : Nat → T} (h : Match ω e d v)
    (a : ArithmeticSemiterm ξ n) : tt d (ω a) = (tt e a).sub v := by
  induction a with
  | bvar i => exact h.bv i
  | fvar x => exact h.fv x
  | func f w ih => cases f <;> simp only [Rew.func,tt,T.sub,Function.comp_apply,ih]

theorem tt_shift (a : ArithmeticSemiterm ξ n) :
    tt e (Rew.bShift a) = (tt e a).sub (fun i => .bv (i+1)) :=
  Match.term (ω := Rew.bShift) (e := e) (d := e) (v := fun i => .bv (i+1))
    ⟨fun _ => rfl,fun _ => rfl⟩ a

theorem Match.lift {ω : Rew ℒₒᵣ ξ n ζ m} {v : Nat → T} (h : Match ω e d v) :
    Match ω.q e d (up v) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [Rew.q_bvar_succ,tt_shift,h.bv]
      rfl
  · intro x
    rw [Rew.q_fvar,tt_shift,h.fv]
    rfl

theorem Match.formula {ω : Rew ℒₒᵣ ξ n ζ m} {v : Nat → T} (h : Match ω e d v)
    (a : ArithmeticSemiformula ξ n) : ff d (Semiformula.rewAux ω a) = (ff e a).sub v := by
  induction a generalizing m v with
  | verum => rfl
  | falsum => rfl
  | rel r w | nrel r w => cases r <;>
      simp only [Semiformula.rewAux,ff,F.sub,Function.comp_apply,h.term]
  | and a b ha hb | or a b ha hb =>
      simp only [Semiformula.rewAux,ff,F.sub,ha h,hb h]
  | all a ha | exs a ha =>
      simp only [Semiformula.rewAux,ff,F.sub,ha h.lift]

theorem ff_neg (a : ArithmeticSemiformula ξ n) :
    ff e (Semiformula.neg a) = (ff e a).neg := by
  induction a with
  | rel r w | nrel r w => cases r <;> rfl
  | _ => simp only [Semiformula.neg,ff,F.neg, *]

def args (d : ζ → Nat) (ω : Rew ℒₒᵣ ξ n ζ m) :=
  List.ofFn (fun i : Fin n => tt d (ω (.bvar i)))

theorem ff_rew (e : ξ → Nat) (d : ζ → Nat) (ω : Rew ℒₒᵣ ξ n ζ m)
    (a : ArithmeticSemiformula ξ n) (h : ∀ x : ξ, tt d (ω (.fvar x)) = .fv (e x)) :
    ff d (Semiformula.rewAux ω a) = (ff e a).applyList (args d ω) := by
  apply Match.formula (v := fun i => (getElem? (args d ω) i).getD .zero)
  refine ⟨?_,h⟩
  intro i
  rw [List.getElem?_eq_getElem (by simp [args])]
  simp [args]

theorem ff_rew_closed (d : ζ → Nat) (ω : Rew ℒₒᵣ Empty n ζ m) (a : ArithmeticSemisentence n) :
    ff d (Semiformula.rewAux ω a) = (ff Empty.elim a).applyList (args d ω) :=
  ff_rew _ _ _ _ (fun i => i.elim)

#print axioms ff_rew
#print axioms ff_rew_closed
#print axioms ff_neg
end TruthLib.RigidityFullReflection.Frozen
