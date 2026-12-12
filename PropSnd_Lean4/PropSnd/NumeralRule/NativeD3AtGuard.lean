import PropSnd.NumeralRule.NativeD1OpaqueWire
import PropSnd.NumeralRule.PositiveHistoryD3NativeInduction

/-! Production of the exact normalized rank-evaluation premise consumed by
open D3. The input sentence may be the output of any certified wire, and
in particular the opaque Löb fixed point. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (Circuit seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold

open PropSnd.Witness WitnessVectorBase PositiveHistory NativeLobOpaqueDiagonal

omit [V ⊧ₘ* 𝗣𝗔] in
theorem quadSlots {n : Nat} (v : Fin n → V) (i j k l : Fin n) :
    (fun r => FirstOrder.Semiterm.val (standardModel V) v Empty.elim
      (![(#i : ClosedSemiterm ℒₒᵣ n),#j,#k,#l] r)) = ![v i,v j,v k,v l] := by
  funext r; fin_cases r <;> rfl

def d3Coeff (p q : Rel) : Semisentence ℒₒᵣ 4 :=
  “z y K i. !p y i K → !q z i K → !(normalFormula d3AtGraph) z i K y”

attribute [local irreducible] d3AtGraph vectorNamedProvability atW

theorem pa_d3Coeff (w : Wire) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' d3Coeff w.relation (atW vectorNamedProvability w).relation := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,d3Coeff,tripleSlots,quadSlots,normalFormula_eval]
  intro i K y z hy hz
  rw [w.exactGraph] at hy
  rw [(atW vectorNamedProvability w).exactGraph,atW_exact] at hz
  rw [d3AtGraph_read]
  exact hy.symm ▸ hz

def at4 (z i K y : V) : F V 0 :=
  (⌜normalFormula d3AtGraph⌝ : F V 4).subst ![SNum z,SNum i,SNum K,SNum y]

theorem d3Coeff_literal (p q : Rel) (i K y z : V) :
    ((⌜d3Coeff p q⌝ : F V 4).subst ![SNum z,SNum y,SNum K,SNum i]) =
      (at3 p y i K ➝ at3 q z i K ➝ at4 z i K y) := by
  simp [d3Coeff,at3,at4,Semiformula.imp_def]
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![SNum z,SNum y,SNum K,SNum i]
  exact ⟨reindex p ![(#1 : ClosedSemiterm ℒₒᵣ 4),#3,#2] v
      ![SNum y,SNum i,SNum K] (by intro j; fin_cases j <;> simp [v]),
    reindex q ![(#0 : ClosedSemiterm ℒₒᵣ 4),#3,#2] v
      ![SNum z,SNum i,SNum K] (by intro j; fin_cases j <;> simp [v]),
    reindex (normalFormula d3AtGraph) ![(#0 : ClosedSemiterm ℒₒᵣ 4),#3,#2,#1] v
      ![SNum z,SNum i,SNum K,SNum y] (by intro j; fin_cases j <;> simp [v])⟩

def d3AtGuardP (w : Wire) : Program :=
  let t := atW vectorNamedProvability w
  let s := seedFour (d3Coeff w.relation t.relation) (pa_d3Coeff w)
    [.fst .arg,.snd .arg,w.value,t.value]
  .fst (mp (mp s w.certificate) t.certificate)

attribute [local irreducible] seedFour mpState

theorem d3AtGuardP_checked (w : Wire) (i K : V) :
    let y := w.value.eval ⟪i,K⟫
    let z := Internal.atCode vectorNamedProvability i K y
    Proof 0 ((d3AtGuardP w).eval ⟪i,K⟫) (at4 z i K y).val := by
  let u := (⟪i,K⟫ : V)
  let t := atW vectorNamedProvability w
  let y := w.value.eval u
  let z := t.value.eval u
  let s := seedFour (d3Coeff w.relation t.relation) (pa_d3Coeff w)
    [.fst .arg,.snd .arg,w.value,t.value]
  let A := at3 w.relation y i K
  let B := at3 t.relation z i K
  let C := at4 z i K y
  have hs := seedFour_checked (d3Coeff w.relation t.relation) (pa_d3Coeff w) u
    (.fst .arg) (.snd .arg) w.value t.value
  have ht : π₂ (s.eval u) = (A ➝ B ➝ C).val := by
    refine hs.2.trans ?_
    simp only [u,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
    exact congrArg (fun f : F V 0 => f.val)
      (d3Coeff_literal w.relation t.relation i K y z)
  have h₁ := checkedState (p:=A) (q:=B ➝ C) hs.1 ht (w.checked i K)
  have h₂ := checkedNext (p:=B) (q:=C) h₁ (t.checked i K)
  dsimp only
  rw [←atW_exact]
  simp only [d3AtGuardP,mp,Program.eval_fst,Program.eval_call,Program.eval_pair]
  exact h₂.1

def d3OpaqueGuardP := d3AtGuardP (diagW vectorNamedProvability)

theorem d3OpaqueGuardP_checked (i K : V) :
    let L := opaqueDiag vectorNamedProvability i K
    let R := Internal.atCode vectorNamedProvability i K
    Proof 0 (d3OpaqueGuardP.eval ⟪i,K⟫) (at4 (R L) i K L).val := by
  have h := d3AtGuardP_checked (diagW vectorNamedProvability) i K
  dsimp only at h
  rw [diagW_exact] at h
  exact h

end
end PropSnd.NumeralRule.NativeD1Wire
