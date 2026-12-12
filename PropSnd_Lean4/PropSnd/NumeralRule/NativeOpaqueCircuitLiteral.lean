import PropSnd.NumeralRule.NativeOpaqueCircuitCoefficients

namespace PropSnd.NumeralRule.NativeOpaqueCircuit
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize NativeLiteralVectorImp
open FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

def instanceF (c : Circuit) (z a b : V) : F V 0 :=
  (⌜c.graph⌝ : F V 3).subst ![SNum z,SNum a,SNum b]

open private subst_quote_closed tagNumeral_inst from PropSnd.NumeralRule.NativeLiteralVectorImpTarget

attribute [local irreducible] Circuit.graph

theorem pair_literal (p q : Circuit) (a b x y : V) :
    let z := ⟪x,y⟫
    ((⌜pairCoeff p q⌝ : F V 5).subst ![SNum z,SNum y,SNum x,SNum b,SNum a]) =
      (instanceF p x a b ➝ instanceF q y a b ➝ NativeLiteralPairProof.targetF x y ➝
        instanceF (.pair p q) z a b) := by
  dsimp only
  simp [pairCoeff,instanceF,NativeLiteralPairProof.targetF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 := ![SNum ⟪x,y⟫,SNum y,SNum x,SNum b,SNum a]
  exact ⟨subst_quote_closed p.graph ![(#2 : ClosedSemiterm ℒₒᵣ 5),#4,#3] w
      ![SNum x,SNum a,SNum b] (by intro i; fin_cases i <;> simp [w]),
    subst_quote_closed q.graph ![(#1 : ClosedSemiterm ℒₒᵣ 5),#4,#3] w
      ![SNum y,SNum a,SNum b] (by intro i; fin_cases i <;> simp [w]),
    subst_quote_closed NativeLiteralPairProof.graph ![(#0 : ClosedSemiterm ℒₒᵣ 5),#2,#1] w
      ![SNum ⟪x,y⟫,SNum x,SNum y] (by intro i; fin_cases i <;> simp [w]),
    subst_quote_closed (Circuit.pair p q).graph ![(#0 : ClosedSemiterm ℒₒᵣ 5),#4,#3] w
      ![SNum ⟪x,y⟫,SNum a,SNum b] (by intro i; fin_cases i <;> simp [w])⟩

theorem tag_literal (k : Nat) (p : Circuit) (a b x e : V) :
    let z := x*4+(k:V)
    ((⌜tagCoeff k p⌝ : F V 5).subst ![SNum z,SNum x,SNum b,SNum a,SNum e]) =
      (instanceF p x a b ➝ NativeLiteralMulAddGraph.targetF x 4 (k:V) ➝
        instanceF (.tag k p) z a b) := by
  dsimp only
  simp [tagCoeff,instanceF,NativeLiteralMulAddGraph.targetF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 := ![SNum (x*4+(k:V)),SNum x,SNum b,SNum a,SNum e]
  exact ⟨subst_quote_closed p.graph ![(#1 : ClosedSemiterm ℒₒᵣ 5),#3,#2] w
      ![SNum x,SNum a,SNum b] (by intro i; fin_cases i <;> simp [w]),
    subst_quote_closed NativeLiteralMulAddGraph.graph ![(#0 : ClosedSemiterm ℒₒᵣ 5),#1,tagNumeral 4,tagNumeral k] w
      ![SNum (x*4+(k:V)),SNum x,SNum 4,SNum (k:V)] (by
        intro i; fin_cases i <;> simp [w,tagNumeral_inst,Nat.cast_ofNat] <;> rfl),
    subst_quote_closed (Circuit.tag k p).graph ![(#0 : ClosedSemiterm ℒₒᵣ 5),#3,#2] w
      ![SNum (x*4+(k:V)),SNum a,SNum b] (by intro i; fin_cases i <;> simp [w])⟩

theorem num_literal (p : Circuit) (a b x e : V) :
    let z := Code.num x
    ((⌜numCoeff p⌝ : F V 5).subst ![SNum z,SNum x,SNum b,SNum a,SNum e]) =
      (instanceF p x a b ➝ NativeOldNumeralGraph.instanceF z x ➝
        instanceF (.num p) z a b) := by
  dsimp only
  simp [numCoeff,instanceF,NativeOldNumeralGraph.instanceF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 := ![SNum (Code.num x),SNum x,SNum b,SNum a,SNum e]
  exact ⟨subst_quote_closed p.graph ![(#1 : ClosedSemiterm ℒₒᵣ 5),#3,#2] w
      ![SNum x,SNum a,SNum b] (by intro i; fin_cases i <;> simp [w]),
    subst_quote_closed NativeOldNumeralGraph.G ![(#0 : ClosedSemiterm ℒₒᵣ 5),#1] w
      ![SNum (Code.num x),SNum x] (by intro i; fin_cases i <;> simp [w]),
    subst_quote_closed (Circuit.num p).graph ![(#0 : ClosedSemiterm ℒₒᵣ 5),#3,#2] w
      ![SNum (Code.num x),SNum a,SNum b] (by intro i; fin_cases i <;> simp [w])⟩

end
end PropSnd.NumeralRule.NativeOpaqueCircuit
