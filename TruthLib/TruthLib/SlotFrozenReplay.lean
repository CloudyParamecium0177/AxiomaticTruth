import TruthLib.SlotFrozenProof

namespace TruthLib.RigidityFullReflection.Frozen
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open ATPortableBounded.SlotDictionary ATPortableBounded.SlotDictionary.Frozen
open Lean Meta

attribute [local irreducible] Semiformula.neg Semiformula.rewAux
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

def emptyCode : Empty → Nat := Empty.elim
def natCode : Nat → Nat := id

meta def sourceMap (ξ : Expr) : MetaM Expr := do
  let ty ← whnf ξ
  if ty.isConstOf ``Empty then return mkConst ``emptyCode
  if ty.isConstOf ``Nat then return mkConst ``natCode
  throwError "unexpected free variables {ty}"

partial def printNat (n : Expr) : MetaM Nat := do
  let v ← whnf n
  if let some j := v.rawNatLit? then return j
  if v.isAppOf ``Nat.succ then return (← printNat v.appArg!) + 1
  if v.isConstOf ``Nat.zero then return 0
  throwError "not a numeral: {v}"

partial def printT (t : Expr) : MetaM String := do
  let x ← whnf t
  let a := x.getAppArgs
  match x.getAppFn.constName? with
  | some ``T.bv => return s!"(.bv {← printNat a[0]!})"
  | some ``T.fv => return s!"(.fv {← printNat a[0]!})"
  | some ``T.zero => return ".zero"
  | some ``T.one => return ".one"
  | some ``T.add => return s!"(.add {← printT a[0]!} {← printT a[1]!})"
  | some ``T.mul => return s!"(.mul {← printT a[0]!} {← printT a[1]!})"
  | _ => throwError "unexpected term: {x.getAppFn}"

partial def printVec (v : Expr) : MetaM (List String) := do
  let x ← whnf v
  if x.isAppOf ``List.nil then return []
  if !x.isAppOf ``List.cons then throwError "not a list: {x.getAppFn}"
  return (← printT x.getAppArgs[1]!) :: (← printVec x.getAppArgs[2]!)

meta def printAtom (f : Expr) : MetaM String := do
  let x ← whnf f
  if !x.isAppOf ``F.atom then throwError "not an atom: {x.getAppFn}"
  let a := x.getAppArgs
  return s!".atom {(← whnf a[0]!).isConstOf ``Bool.true} {(← whnf a[1]!).isConstOf ``Bool.true} {← printT a[2]!} {← printT a[3]!}"

structure Table where
  ids : Std.HashMap Expr Nat := {}
  defs : Array String := #[]

/-- Unwrap the hierarchy proof at head only. Negation and rewrites
remain visible as syntax nodes at every recursive occurrence. -/
meta def formulaHead (f : Expr) : MetaM Expr := do
  let x ← whnf f
  if x.isAppOf ``Bounding.HierarchySymbol.Semiformula.val then
    let a ← withTransparency .all (whnf x.appArg!)
    return ← whnf (mkApp x.appFn! a)
  return x

partial def walk (f : Expr) : StateT Table MetaM Nat := do
  if let some i := (← get).ids[f]? then return i
  let φ ← formulaHead f
  let a := φ.getAppArgs
  let rhs ← match φ.getAppFn.constName? with
    | some ``Semiformula.verum => pure ".top"
    | some ``Semiformula.falsum => pure ".bot"
    | some ``Semiformula.rel | some ``Semiformula.nrel => do
      let e ← sourceMap a[1]!
      printAtom (← mkAppM ``ff #[e,φ])
    | some ``Semiformula.and => do pure s!".conj w{← walk a[3]!} w{← walk a[4]!}"
    | some ``Semiformula.or => do pure s!".disj w{← walk a[3]!} w{← walk a[4]!}"
    | some ``Semiformula.all => do pure s!".all w{← walk a[3]!}"
    | some ``Semiformula.exs => do pure s!".exs w{← walk a[3]!}"
    | some ``Semiformula.neg => do pure s!".neg w{← walk a[3]!}"
    | some ``Semiformula.rewAux => do
      let d ← sourceMap a[2]!
      let v ← printVec (← mkAppM ``args #[d,a[5]!])
      pure s!".applyList [{String.intercalate "," v}] w{← walk a[6]!}"
    | _ => throwError "unexpected formula {φ.getAppFn} of arity {a.size}: {φ}"
  let i := (← get).defs.size
  modify fun t => {ids := t.ids.insert f i, defs := t.defs.push rhs}
  return i

open RigidityCompactStages
def smallRoot : ArithmeticSentence := FirstOrder.Theory.Eq.trans ℒₒᵣ
noncomputable def largeRoot : ArithmeticSemiformula Nat 2 := sigmaContext


/-- Actual kernel proof replay. No trusted hash, oracle, external
    evaluator or Boolean decision enters the proof. -/
partial def replay (f : Expr) (code : Expr) : StateT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some p  := (← get).get? f then return p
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
      let p ← replay a[3]! b[0]!
      let r ← replay a[4]! b[1]!
      pure <| mkAppN (mkConst lemmaName) #[a[1]!,a[2]!,e,a[3]!,a[4]!,b[0]!,b[1]!,p,r]
    | some ``Semiformula.all | some ``Semiformula.exs | some ``Semiformula.neg => do
      let lemmaName := if φ.isAppOf ``Semiformula.all then ``certAll else
        if φ.isAppOf ``Semiformula.exs then ``certEx else ``certNeg
      let e ← sourceMap a[1]!
      let p ← replay a[3]! b[0]!
      pure <| mkAppN (mkConst lemmaName) #[a[1]!,a[2]!,e,a[3]!,b[0]!,p]
    | some ``Semiformula.rewAux => do
      let d ← sourceMap a[2]!
      let p ← replay a[6]! b[1]!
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

elab "verify_frozen" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_,lhs,rhs) := (← goal.getType).eq? | throwError "not an equality"
  unless lhs.isAppOf ``ff do throwError "expected ff"
  let (p, _) ← (replay lhs.appArg! rhs).run {}
  goal.assign p
  replaceMainGoal []

end TruthLib.RigidityFullReflection.Frozen
