import TruthLib.SlotFrozenCheck
namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open ATPortableBounded.SlotDictionary ATPortableBounded.SlotDictionary.Frozen

variable {ξ ζ : Type} {e : ξ → Nat} {d : ζ → Nat} {n m : Nat}

theorem certAnd (e : ξ → Nat) (a b : ArithmeticSemiformula ξ n) (x y : F)
    (h : ff e a = x) (k : ff e b = y) :
    ff e (.and a b) = .conj x y := congrArg₂ F.conj h k

theorem certOr (e : ξ → Nat) (a b : ArithmeticSemiformula ξ n) (x y : F)
    (h : ff e a = x) (k : ff e b = y) :
    ff e (.or a b) = .disj x y := congrArg₂ F.disj h k

theorem certAll (e : ξ → Nat) (a : ArithmeticSemiformula ξ (n+1)) (x : F)
    (h : ff e a = x) : ff e (Semiformula.all a) = .all x := congrArg F.all h

theorem certEx (e : ξ → Nat) (a : ArithmeticSemiformula ξ (n+1)) (x : F)
    (h : ff e a = x) : ff e (Semiformula.exs a) = .exs x := congrArg F.exs h

theorem certNeg (e : ξ → Nat) (a : ArithmeticSemiformula ξ n) (x : F)
    (h : ff e a = x) : ff e (Semiformula.neg a) = .neg x :=
  (ff_neg a).trans (congrArg F.neg h)

theorem certRew (d : ζ → Nat) (ω : Rew ℒₒᵣ Empty n ζ m) (a : ArithmeticSemisentence n) (x : F)
    (h : ff Empty.elim a = x) :
    ff d (Semiformula.rewAux ω a) = .applyList (args d ω) x :=
  (ff_rew_closed _ _ _).trans (congrArg (F.applyList (args d ω)) h)

theorem certRewNat (ω : Rew ℒₒᵣ Nat n Nat m) (a : ArithmeticSemiformula Nat n) (x : F)
    (h : ff id a = x) (fix : ∀ i : Nat, tt id (ω (.fvar i)) = .fv i) :
    ff id (Semiformula.rewAux ω a) = .applyList (args id ω) x :=
  (ff_rew id id _ _ fix).trans (congrArg (F.applyList (args id ω)) h)

#print axioms certRew
#print axioms certRewNat
end TruthLib.RigidityFullReflection.Frozen
