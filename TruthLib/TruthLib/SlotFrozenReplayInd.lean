import TruthLib.SlotFrozenGraphCheck
import TruthLib.SlotFrozenDataInduction
namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open ATPortableBounded.SlotDictionary ATPortableBounded.SlotDictionary.Frozen
open Lean Meta

attribute [local irreducible] Semiformula.neg Semiformula.rewAux indBodyValGraph
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

partial def replayInd (f : Expr) (code : Expr) : StateT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some p  := (← get).get? f then return p
  let x ← whnf f
  if x.isAppOf ``Bounding.HierarchySymbol.Semiformula.val && x.appArg!.isConstOf ``indBodyValGraph then
    return mkConst ``checkedIndBody
  let φ ← formulaHead f
  let .const q _ := code | throwError "expected expression name"
  let some body := (← getConstInfo q).value? | throwError "missing node definition"
  let b := body.getAppArgs
  let a := φ.getAppArgs
  let pr ← match φ.getAppFn.constName? with
    | some ``Semiformula.verum | some ``Semiformula.falsum
    | some ``Semiformula.rel | some ``Semiformula.nrel => do
      pure (← mkEqRefl code)
    | some ``Semiformula.and | some ``Semiformula.or => do
      let lemmaName := if φ.isAppOf ``Semiformula.and then ``certAnd else ``certOr
      let e ← sourceMap a[1]!
      let p ← replayInd a[3]! b[0]!
      let r ← replayInd a[4]! b[1]!
      pure <| mkAppN (mkConst lemmaName) #[a[1]!,a[2]!,e,a[3]!,a[4]!,b[0]!,b[1]!,p,r]
    | some ``Semiformula.all | some ``Semiformula.exs | some ``Semiformula.neg => do
      let lemmaName := if φ.isAppOf ``Semiformula.all then ``certAll else
        if φ.isAppOf ``Semiformula.exs then ``certEx else ``certNeg
      let e ← sourceMap a[1]!
      let p ← replayInd a[3]! b[0]!
      pure <| mkAppN (mkConst lemmaName) #[a[1]!,a[2]!,e,a[3]!,b[0]!,p]
    | some ``Semiformula.rewAux => do
      let d ← sourceMap a[2]!
      let p ← replayInd a[6]! b[1]!
      if (← whnf a[1]!).isConstOf ``Empty then
        pure <| mkAppN (mkConst ``certRew) #[a[2]!,a[3]!,a[4]!,d,a[5]!,a[6]!,b[1]!,p]
      else
        let fixed ← withLocalDeclD `i (mkConst ``Nat) fun i => do
          let pf ← mkEqRefl (mkApp (mkConst ``T.fv) i)
          mkLambdaFVars #[i] pf
        pure <| mkAppN (mkConst ``certRewNat) #[a[3]!,a[4]!,a[5]!,a[6]!,b[1]!,p,fixed]
    | _ => throwError "unexpected formula {φ.getAppFn} of arity {a.size}: {φ}"
  modify fun s => s.insert f pr
  return pr

open Lean.Elab.Tactic

elab "verify_ind" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_,lhs,rhs) := (← goal.getType).eq? | throwError "not an equality"
  unless lhs.isAppOf ``ff do throwError "expected ff"
  let (p, _) ← (replayInd lhs.appArg! rhs).run {}
  goal.assign p
  replaceMainGoal []

end TruthLib.RigidityFullReflection.Frozen
