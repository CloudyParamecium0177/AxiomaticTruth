import PropSnd.NumeralRule.NativeD1WireGraph
import PropSnd.NumeralRule.NativeGroundBoxSeed
import PropSnd.NumeralRule.NativeMPState

namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500
abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

def at3 (p : Rel) (z a b : V) : F V 0 :=
  (⌜p⌝ : F V 3).subst ![SNum z,SNum a,SNum b]

def inputP (second : Bool) : Program := if second then .snd .arg else .fst .arg

def fieldP (second right : Bool) : Program := if right then .snd (inputP second) else .fst (inputP second)

def fieldState (second right : Bool) : Program :=
  let seed := seedFour (fieldCoeff second right) (pa_fieldCoeff second right)
    [.fst .arg,.snd .arg,fieldP second right,fieldP second (!right)]
  let input := inputP second
  .call mpState (.pair seed (.call NativeLiteralPairProof.pairProof (.pair (.fst input) (.snd input))))

private theorem iEval (second : Bool) (a b : V) :
    (inputP second).eval ⟪a,b⟫ = if second then b else a := by
  cases second <;> simp [inputP]
private theorem fEval (second right : Bool) (a b : V) :
    (fieldP second right).eval ⟪a,b⟫ =
      let v := if second then b else a
      if right then π₂ v else π₁ v := by
  cases right <;> simp [fieldP,iEval]

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed in
theorem field_literal (second right : Bool) (a b : V) :
    let u := if second then b else a
    let z := if right then π₂ u else π₁ u
    let t := if right then π₁ u else π₂ u
    ((⌜fieldCoeff second right⌝ : F V 4).subst ![SNum t,SNum z,SNum b,SNum a]) =
      (NativeLiteralPairProof.targetF (π₁ u) (π₂ u) ➝ at3 (field second right) z a b) := by
  cases second <;> cases right <;>
    simp only [Bool.false_eq_true,if_false,if_true] <;>
    simp [fieldCoeff,NativeLiteralPairProof.targetF,at3,Semiformula.imp_def] <;>
    constructor
  · exact reindex _ ![(#3 : ClosedSemiterm ℒₒᵣ 4),#1,#0] _ _ (by
      intro j; fin_cases j <;> simp <;> rfl)
  · exact reindex _ ![(#1 : ClosedSemiterm ℒₒᵣ 4),#3,#2] _ _ (by
      intro j; fin_cases j <;> simp)
  · exact reindex _ ![(#3 : ClosedSemiterm ℒₒᵣ 4),#0,#1] _ _ (by
      intro j; fin_cases j <;> simp <;> rfl)
  · exact reindex _ ![(#1 : ClosedSemiterm ℒₒᵣ 4),#3,#2] _ _ (by
      intro j; fin_cases j <;> simp)
  · exact reindex _ ![(#2 : ClosedSemiterm ℒₒᵣ 4),#1,#0] _ _ (by
      intro j; fin_cases j <;> simp <;> rfl)
  · exact reindex _ ![(#1 : ClosedSemiterm ℒₒᵣ 4),#3,#2] _ _ (by
      intro j; fin_cases j <;> simp)
  · exact reindex _ ![(#2 : ClosedSemiterm ℒₒᵣ 4),#0,#1] _ _ (by
      intro j; fin_cases j <;> simp <;> rfl)
  · exact reindex _ ![(#1 : ClosedSemiterm ℒₒᵣ 4),#3,#2] _ _ (by
      intro j; fin_cases j <;> simp)

attribute [local irreducible] field NativeLiteralPairProof.graph

theorem fieldState_checked (second right : Bool) (a b : V) :
    let d := (fieldState second right).eval ⟪a,b⟫
    let f := (at3 (field second right) ((fieldP second right).eval ⟪a,b⟫) a b).val
    Proof 0 (π₁ d) f ∧ π₂ d = f := by
  let u := if second then b else a
  let z := (fieldP second right).eval ⟪a,b⟫
  let t := (fieldP second (!right)).eval ⟪a,b⟫
  let s := seedFour (fieldCoeff second right) (pa_fieldCoeff second right)
    [.fst .arg,.snd .arg,fieldP second right,fieldP second (!right)]
  have hs := seedFour_checked (fieldCoeff second right) (pa_fieldCoeff second right) (⟪a,b⟫:V)
    (.fst .arg) (.snd .arg) (fieldP second right) (fieldP second (!right))
  let A := NativeLiteralPairProof.targetF (π₁ u) (π₂ u)
  let B := at3 (field second right) z a b
  have ht : π₂ (s.eval ⟪a,b⟫) = (A ➝ B).val := by
    refine hs.2.trans ?_
    have h := congrArg (fun p : F V 0 => p.val) (field_literal second right a b)
    simp only [Program.eval_snd,Program.eval_fst,Program.eval_arg,pi₁_pair,pi₂_pair,
      fEval,A,B,z,u]
    cases right <;> exact h
  rw [Bootstrapping.Semiformula.imp_def A B] at ht
  have hm := (mpState_checked A.isSemiformula B.isSemiformula ht hs.1
    (NativeLiteralPairProof.pairProof_checked (π₁ u) (π₂ u))).symm
  have e : (fieldState second right).eval ⟪a,b⟫ =
      mpState.eval ⟪s.eval ⟪a,b⟫, NativeLiteralPairProof.pairProof.eval ⟪π₁ u,π₂ u⟫⟫ := by
    simp only [fieldState,s,Program.eval_call,Program.eval_pair,Program.eval_fst,
      Program.eval_snd,iEval,u]
  dsimp only
  rw [e]
  exact hm

end
end PropSnd.NumeralRule.NativeD1Wire
