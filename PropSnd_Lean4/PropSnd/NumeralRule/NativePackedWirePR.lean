import PropSnd.NumeralRule.NativeD3AtGuard
import PropSnd.NumeralRule.NativeD1OpaqueBox

/-! A wire can be applied to *two* freely supplied parameters K,w as its
right input. The output target is a prescribed ternary graph relation, not
a graph with a coded-pair input. No certificate for w is assumed. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold
open private graph_eval from PropSnd.NumeralRule.NativeLiteralPairProof

def PackedTransport (p : Wire) (g : Semisentence ℒₒᵣ 4) : Prop :=
  ∀ {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (i K w : M),
    Semiformula.Evalbm M ![p.value.eval ⟪i,K,w⟫,i,K,w] g

def packedCoeff (r : Rel) (g : Semisentence ℒₒᵣ 4) : Semisentence ℒₒᵣ 5 :=
  “z s w K i. !NativeLiteralPairProof.graph s K w → !r z i s → !g z i K w”

theorem pa_packedCoeff (p : Wire) (g : Semisentence ℒₒᵣ 4) (h : PackedTransport p g) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' packedCoeff p.relation g := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,packedCoeff,tripleSlots,quadSlots,graph_eval,p.exactGraph]
  intro i K w
  exact h i K w

def packedAt (g : Semisentence ℒₒᵣ 4) (z i K w : V) : F V 0 :=
  (⌜g⌝ : F V 4).subst ![SNum z,SNum i,SNum K,SNum w]

theorem packedCoeff_literal (r : Rel) (g : Semisentence ℒₒᵣ 4) (i K w z : V) :
    (⌜packedCoeff r g⌝ : F V 5).subst ![SNum z,SNum ⟪K,w⟫,SNum w,SNum K,SNum i] =
      (NativeLiteralPairProof.targetF K w ➝ at3 r z i ⟪K,w⟫ ➝ packedAt g z i K w) := by
  simp [packedCoeff,NativeLiteralPairProof.targetF,at3,packedAt,Semiformula.imp_def]
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 := ![SNum z,SNum ⟪K,w⟫,SNum w,SNum K,SNum i]
  exact ⟨reindex NativeLiteralPairProof.graph ![(#1 : ClosedSemiterm ℒₒᵣ 5),#3,#2] v
      ![SNum ⟪K,w⟫,SNum K,SNum w] (by intro j; fin_cases j <;> simp [v]),
    reindex r ![(#0 : ClosedSemiterm ℒₒᵣ 5),#4,#1] v
      ![SNum z,SNum i,SNum ⟪K,w⟫] (by intro j; fin_cases j <;> simp [v]),
    reindex g ![(#0 : ClosedSemiterm ℒₒᵣ 5),#4,#3,#2] v
      ![SNum z,SNum i,SNum K,SNum w] (by intro j; fin_cases j <;> simp [v])⟩

def packedState (p : Wire) (g : Semisentence ℒₒᵣ 4) (h : PackedTransport p g) : Program :=
  let s := seedFive (packedCoeff p.relation g) (pa_packedCoeff p g h)
    [.fst .arg,.fst (.snd .arg),.snd (.snd .arg),.snd .arg,p.value]
  mp (mp s (.call NativeLiteralPairProof.pairProof (.snd .arg))) p.certificate

attribute [local irreducible] seedFive mpState NativeLiteralPairProof.pairProof

theorem packedState_checked (p : Wire) (g : Semisentence ℒₒᵣ 4) (h : PackedTransport p g) (i K w : V) :
    let s := (packedState p g h).eval ⟪i,K,w⟫
    let f := (packedAt g (p.value.eval ⟪i,K,w⟫) i K w).val
    Proof 0 (π₁ s) f ∧ π₂ s = f := by
  let u := (⟪i,K,w⟫ : V)
  let z := p.value.eval u
  let s := seedFive (packedCoeff p.relation g) (pa_packedCoeff p g h)
    [.fst .arg,.fst (.snd .arg),.snd (.snd .arg),.snd .arg,p.value]
  let A := NativeLiteralPairProof.targetF K w
  let B := at3 p.relation z i ⟪K,w⟫
  let C := packedAt g z i K w
  have hs := seedFive_checked (packedCoeff p.relation g) (pa_packedCoeff p g h) u
    (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg)) (.snd .arg) p.value
  have ht : π₂ (s.eval u) = (A ➝ B ➝ C).val := by
    refine hs.2.trans ?_
    simp only [u,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
    exact congrArg (fun f : F V 0 => f.val) (packedCoeff_literal p.relation g i K w z)
  have h₁ := checkedState (p:=A) (q:=B ➝ C) hs.1 ht (NativeLiteralPairProof.pairProof_checked K w)
  have h₂ := checkedNext (p:=B) (q:=C) h₁ (p.checked i ⟪K,w⟫)
  simp only [packedState,mp,Program.eval_snd,Program.eval_arg,
    Program.eval_call,Program.eval_pair,pi₂_pair]
  exact h₂

theorem paVerifiesPacked (p : Wire) (g : Semisentence ℒₒᵣ 4) (h : PackedTransport p g) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs (.fst (packedState p g h)) (.snd (packedState p g h)) := by
  apply pa_outputs
  intro M _ _ x
  have e : x = ⟪π₁ x,π₁ (π₂ x),π₂ (π₂ x)⟫ := by simp
  have hs := packedState_checked p g h (π₁ x) (π₁ (π₂ x)) (π₂ (π₂ x))
  rw [e,Program.eval_fst,Program.eval_snd,hs.2]
  exact hs.1

end
end PropSnd.NumeralRule.NativeD1Wire
