import TruthLib.SlotFrozenReplay
import TruthLib.SlotFrozenRootsCheck

namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open ATPortableBounded.SlotDictionary ATPortableBounded.SlotDictionary.Frozen

theorem certCons (a : ArithmeticSentence) (l : List ArithmeticSentence) (u : F) (v : List F)
    (h : ff Empty.elim a = u) (k : l.map (ff Empty.elim) = v) :
    (a :: l).map (ff Empty.elim) = u :: v := congrArg₂ List.cons h k

theorem certConst (n : Nat) (a : ArithmeticSemisentence n) (x : F)
    (h : ff Empty.elim a = x) : freezeR (.const a) = .const x := congrArg R.const h

theorem certSubst (n m : Nat) (a : Macro n) (v : Fin n → ClosedSemiterm ℒₒᵣ m) (x : R)
    (h : freezeR a = x) : freezeR (.subst a v) = .subst x (vectorData v) :=
  congrArg (fun r => R.subst r (vectorData v)) h

theorem certRConj (n : Nat) (a b : Macro n) (x y : R) (h : freezeR a = x) (k : freezeR b = y) :
    freezeR (.conj a b) = .conj x y := congrArg₂ R.conj h k

theorem certRDisj (n : Nat) (a b : Macro n) (x y : R) (h : freezeR a = x) (k : freezeR b = y) :
    freezeR (.disj a b) = .disj x y := congrArg₂ R.disj h k

theorem certRAll (n : Nat) (a : Macro (n+1)) (x : R) (h : freezeR a = x) :
    freezeR (Macro.all a) = .all x := congrArg R.all h

theorem certRExs (n : Nat) (a : Macro (n+1)) (x : R) (h : freezeR a = x) :
    freezeR (Macro.exs a) = .exs x := congrArg R.exs h

theorem certRNeg (n : Nat) (a : Macro n) (x : R) (h : freezeR a = x) :
    freezeR (Macro.neg a) = .neg x := congrArg R.neg h

open Lean Meta
open Lean.Elab.Tactic
attribute [local irreducible] Semiformula.neg Semiformula.rewAux

partial def replayList (xs ys : Expr) : StateT (Std.HashMap Expr Expr) MetaM Expr := do
  let x ← whnf xs
  let y ← whnf ys
  if x.isAppOf ``List.nil then return ← mkEqRefl y
  if !x.isAppOf ``List.cons || !y.isAppOf ``List.cons then throwError "not matching lists"
  let a := x.getAppArgs
  let b := y.getAppArgs
  let h ← replay a[1]! b[1]!
  let k ← replayList a[2]! b[2]!
  return mkAppN (mkConst ``certCons) #[a[1]!,a[2]!,b[1]!,b[2]!,h,k]

partial def replayR (f code : Expr) : StateT (Std.HashMap Expr Expr) MetaM Expr := do
  let φ ← whnf f
  let a := φ.getAppArgs
  let b := (← whnf code).getAppArgs
  match φ.getAppFn.constName? with
  | some ``TruthLib.RigidityFullReflection.Macro.const =>
    let h ← replay a[1]! b[0]!
    pure <| mkAppN (mkConst ``certConst) #[a[0]!,a[1]!,b[0]!,h]
  | some ``TruthLib.RigidityFullReflection.Macro.sigma
  | some ``TruthLib.RigidityFullReflection.Macro.pi => mkEqRefl code
  | some ``TruthLib.RigidityFullReflection.Macro.neg
  | some ``TruthLib.RigidityFullReflection.Macro.all
  | some ``TruthLib.RigidityFullReflection.Macro.exs =>
    let th := if φ.isAppOf ``TruthLib.RigidityFullReflection.Macro.neg then ``certRNeg else
      if φ.isAppOf ``TruthLib.RigidityFullReflection.Macro.all then ``certRAll else ``certRExs
    let h ← replayR a[1]! b[0]!
    pure <| mkAppN (mkConst th) #[a[0]!,a[1]!,b[0]!,h]
  | some ``TruthLib.RigidityFullReflection.Macro.conj
  | some ``TruthLib.RigidityFullReflection.Macro.disj =>
    let th := if φ.isAppOf ``TruthLib.RigidityFullReflection.Macro.conj then ``certRConj else ``certRDisj
    let h ← replayR a[1]! b[0]!
    let k ← replayR a[2]! b[1]!
    pure <| mkAppN (mkConst th) #[a[0]!,a[1]!,a[2]!,b[0]!,b[1]!,h,k]
  | some ``TruthLib.RigidityFullReflection.Macro.subst =>
    let h ← replayR a[2]! b[0]!
    pure <| mkAppN (mkConst ``certSubst) #[a[0]!,a[1]!,a[2]!,a[3]!,b[0]!,h]
  | _ => throwError "unexpected macro {φ.getAppFn}"

elab "verify_frozen_root" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_,lhs,rhs) := (← goal.getType).eq? | throwError "not an equality"
  let proc := if lhs.isAppOf ``List.map then replayList else replayR
  let (p, _) ← (proc lhs.appArg! rhs).run {}
  goal.assign p
  replaceMainGoal []
end TruthLib.RigidityFullReflection.Frozen
