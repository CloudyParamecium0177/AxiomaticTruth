import PropSnd.NumeralRule.NativeOldNumeralGraphCompiler
import PropSnd.NumeralRule.NativeFiveBinderSpecialize
import PropSnd.NumeralRule.NativeTermReflexivityPR

/-! Fixed finite expression circuits; their numerical leaves may themselves
be arbitrarily large/nonstandard. The graph retains all trace criteria. -/
namespace PropSnd.NumeralRule.NativeOpaqueCircuit
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeFixedNormalize NativeLiteralVectorImp
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

inductive Circuit where
  | left | right | cnst (n : Nat)
  | pair (l r : Circuit)
  | tag (k : Nat) (p : Circuit)
  | num (p : Circuit)

def Circuit.program : Circuit → Program
  | .left => .fst .arg
  | .right => .snd .arg
  | .cnst n => .constant n
  | .pair l r => .pair l.program r.program
  | .tag k p => .tag k p.program
  | .num p => .num p.program

def Circuit.graph : Circuit → Semisentence ℒₒᵣ 3
  | .left => “z a b. z=a”
  | .right => “z a b. z=b”
  | .cnst n => “z a b. z=!!(tagNumeral n)”
  | .pair l r => “z a b. ∃ x y, !(l.graph) x a b ∧ !(r.graph) y a b ∧
      !NativeLiteralPairProof.graph z x y”
  | .tag k p => “z a b. ∃ x, !(p.graph) x a b ∧
      !NativeLiteralMulAddGraph.graph z x !!(tagNumeral 4) !!(tagNumeral k)”
  | .num p => “z a b. ∃ x, !(p.graph) x a b ∧ !NativeOldNumeralGraph.G z x”

open private lit_eval from PropSnd.NumeralRule.NativeLiteralVectorImpArithmetic
open private graph_eval from PropSnd.NumeralRule.NativeLiteralPairProof


set_option maxHeartbeats 1600000 in
theorem Circuit.graph_exact (c : Circuit) (z a b : V) :
    Semiformula.Evalbm V ![z,a,b] c.graph ↔ z = c.program.eval ⟪a,b⟫ := by
  induction c generalizing z with
  | left => simp [Circuit.graph,Circuit.program]
  | right => simp [Circuit.graph,Circuit.program]
  | cnst n => simp [Circuit.graph,Circuit.program,lit_eval]
  | pair l r il ir =>
    simp [Circuit.graph,Circuit.program]
    have h₁ (x y : V) : (fun i => FirstOrder.Semiterm.val (standardModel V)
        ![y,x,z,a,b] Empty.elim (![#1,#3,#4] i)) = ![x,a,b] := by
      funext i; fin_cases i <;> simp
    have h₂ (x y : V) : (fun i => FirstOrder.Semiterm.val (standardModel V)
        ![y,x,z,a,b] Empty.elim (![#0,#3,#4] i)) = ![y,a,b] := by
      funext i; fin_cases i <;> simp
    have h₃ (x y : V) : (fun i => FirstOrder.Semiterm.val (standardModel V)
        ![y,x,z,a,b] Empty.elim (![#2,#1,#0] i)) = ![z,x,y] := by
      funext i; fin_cases i <;> simp
    simp [h₁,h₂,h₃,il,ir,graph_eval]
  | tag k p ih =>
    simp [Circuit.graph,Circuit.program,Program.tag]
    have h₁ (x : V) : (fun i => FirstOrder.Semiterm.val (standardModel V)
        ![x,z,a,b] Empty.elim (![#0,#2,#3] i)) = ![x,a,b] := by
      funext i; fin_cases i <;> simp
    have h₂ (x : V) : (fun i => FirstOrder.Semiterm.val (standardModel V)
        ![x,z,a,b] Empty.elim (![#1,#0,tagNumeral 4,tagNumeral k] i)) = ![z,x,4,(k:V)] := by
      funext i; fin_cases i <;> simp [lit_eval,Nat.cast_ofNat]
    simp [h₁,h₂,ih,NativeLiteralMulAddGraph.graph_read]
  | num p ih =>
    simp [Circuit.graph,Circuit.program,Program.num,Code.interpretShift]
    have h₁ (x : V) : (fun i => FirstOrder.Semiterm.val (standardModel V)
        ![x,z,a,b] Empty.elim (![#0,#2,#3] i)) = ![x,a,b] := by
      funext i; fin_cases i <;> simp
    have h₂ (x : V) : (fun i => FirstOrder.Semiterm.val (standardModel V)
        ![x,z,a,b] Empty.elim (![#1,#0] i)) = ![z,x] := by
      funext i; fin_cases i <;> simp
    simp [h₁,h₂,ih,NativeOldNumeralGraph.G_eval,Code.num]

end
end PropSnd.NumeralRule.NativeOpaqueCircuit
