import PropSnd.NumeralRule.NativeD1FieldProof
import PropSnd.NumeralRule.NativeOpaqueCircuitProof

/-! Certified circuits extended by binary composition. All proof components
are programs, including at nonstandard inputs. The PA coefficients for
wiring are fixed before inputs are supplied. -/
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

structure Wire where
  value : Program
  relation : Rel
  certificate : Program
  exactGraph : ∀ {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (z a b : M),
    Semiformula.Evalbm M ![z,a,b] relation ↔ z = value.eval ⟪a,b⟫
  checked : ∀ {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (a b : M),
    Proof 0 (certificate.eval ⟪a,b⟫) (at3 relation (value.eval ⟪a,b⟫) a b).val

def circuit (c : Circuit) : Wire :=
  ⟨c.program,c.graph,c.proofProgram,c.graph_exact,c.proofProgram_checked⟩

def get (second right : Bool) : Wire where
  value := fieldP second right
  relation := field second right
  certificate := .fst (fieldState second right)
  exactGraph := by
    intro M _ _ z a b
    rw [field_models]
    cases second <;> cases right <;> simp [fieldP,inputP]
  checked := by
    intro M _ _ a b
    rw [Program.eval_fst]
    exact (fieldState_checked second right a b).1

theorem join_literal (p q r : Rel) (z y x b a : V) :
    ((⌜joinCoeff p q r⌝ : F V 5).subst ![SNum z,SNum y,SNum x,SNum b,SNum a]) =
      (at3 p x a b ➝ at3 q y a b ➝ at3 r z x y ➝ at3 (join p q r) z a b) := by
  simp [joinCoeff,at3,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 := ![SNum z,SNum y,SNum x,SNum b,SNum a]
  exact ⟨reindex p ![(#2 : ClosedSemiterm ℒₒᵣ 5),#4,#3] w
      ![SNum x,SNum a,SNum b] (by intro j; fin_cases j <;> simp [w]),
    reindex q ![(#1 : ClosedSemiterm ℒₒᵣ 5),#4,#3] w
      ![SNum y,SNum a,SNum b] (by intro j; fin_cases j <;> simp [w]),
    reindex r ![(#0 : ClosedSemiterm ℒₒᵣ 5),#2,#1] w
      ![SNum z,SNum x,SNum y] (by intro j; fin_cases j <;> simp [w]),
    reindex (join p q r) ![(#0 : ClosedSemiterm ℒₒᵣ 5),#4,#3] w
      ![SNum z,SNum a,SNum b] (by intro j; fin_cases j <;> simp [w])⟩

def Wire.combineValue (p q r : Wire) : Program := .call r.value (.pair p.value q.value)

def mp (state minor : Program) : Program := .call mpState (.pair state minor)

def joinProof (p q r : Wire) : Program :=
  let s := seedFive (joinCoeff p.relation q.relation r.relation)
    (pa_joinCoeff p.relation q.relation r.relation)
    [.fst .arg,.snd .arg,p.value,q.value,p.combineValue q r]
  .fst (mp (mp (mp s p.certificate) q.certificate)
    (.call r.certificate (.pair p.value q.value)))

attribute [local irreducible] seedFive mpState

theorem joinProof_checked (p q r : Wire) (a b : V) :
    Proof 0 ((joinProof p q r).eval ⟪a,b⟫)
      (at3 (join p.relation q.relation r.relation) ((p.combineValue q r).eval ⟪a,b⟫) a b).val := by
  let u := (⟪a,b⟫ : V)
  let x := p.value.eval u
  let y := q.value.eval u
  let z := (p.combineValue q r).eval u
  let s := seedFive (joinCoeff p.relation q.relation r.relation)
    (pa_joinCoeff p.relation q.relation r.relation)
    [.fst .arg,.snd .arg,p.value,q.value,p.combineValue q r]
  let A := at3 p.relation x a b
  let B := at3 q.relation y a b
  let C := at3 r.relation z x y
  let D := at3 (join p.relation q.relation r.relation) z a b
  have hs := seedFive_checked (joinCoeff p.relation q.relation r.relation)
    (pa_joinCoeff p.relation q.relation r.relation) u (.fst .arg) (.snd .arg)
    p.value q.value (p.combineValue q r)
  have ht : π₂ (s.eval u) = (A ➝ B ➝ C ➝ D).val := by
    refine hs.2.trans ?_
    simp only [u,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
    exact congrArg (fun f : F V 0 => f.val)
      (join_literal p.relation q.relation r.relation z y x b a)
  have h₁ := checkedState (p:=A) (q:=B ➝ C ➝ D) hs.1 ht (p.checked a b)
  have h₂ := checkedNext (p:=B) (q:=C ➝ D) h₁ (q.checked a b)
  have hr : Proof 0 (r.certificate.eval ⟪x,y⟫) C.val := by
    dsimp only [C,z,Wire.combineValue]
    rw [Program.eval_call, Program.eval_pair]
    exact r.checked x y
  have h₃ := checkedNext (p:=C) (q:=D) h₂ hr
  simp only [joinProof,mp,Program.eval_fst,Program.eval_call,Program.eval_pair]
  exact h₃.1

def comp (p q r : Wire) : Wire where
  value := p.combineValue q r
  relation := join p.relation q.relation r.relation
  certificate := joinProof p q r
  exactGraph := by
    intro M _ _ z a b
    simp [join_models,p.exactGraph,q.exactGraph,r.exactGraph,Wire.combineValue]
  checked := joinProof_checked p q r

theorem comp_eval (p q r : Wire) (a b : V) :
    (comp p q r).value.eval ⟪a,b⟫ = r.value.eval ⟪p.value.eval ⟪a,b⟫,q.value.eval ⟪a,b⟫⟫ := by
  simp only [comp,Wire.combineValue, Program.eval_call,Program.eval_pair]

end
end PropSnd.NumeralRule.NativeD1Wire
