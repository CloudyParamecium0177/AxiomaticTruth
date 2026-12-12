import PropSnd.NumeralRule.NativeD1JoinProof

/-! Primitive iteration of the certified wires. The accumulator of the
certificate iterator is an actual proof of the current graph instance.
There is no assumption of standardness of the iteration count. -/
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

open private zeroSemiterm from PropSnd.NumeralRule.NativeSentenceProofFold

def graph3 (P : Program) : Rel :=
  “z n b. ∃ u, !pairDef u n b ∧ !(P.graph) z u”

theorem graph3_eval (P : Program) (z n b : V) :
    Semiformula.Evalbm V ![z,n,b] (graph3 P) ↔ z = P.eval ⟪n,b⟫ := by
  have e (u : V) : (fun j => FirstOrder.Semiterm.val (standardModel V) ![u,z,n,b] Empty.elim
      (![(#1 : ClosedSemiterm ℒₒᵣ 4),#0] j)) = ![z,u] := by
    funext j; fin_cases j <;> rfl
  simp [graph3,e,(Program.impl P (V:=V)).spec.iff]

def iterValue (s q : Wire) : Program :=
  .recN (.call s.value (.pair .zero .arg)) (.call q.value (.pair Program.acc Program.par))

theorem iter_zero (s q : Wire) (b : V) :
    (iterValue s q).eval ⟪0,b⟫ = s.value.eval ⟪0,b⟫ := by simp [iterValue]

theorem iter_succ (s q : Wire) (n b : V) :
    (iterValue s q).eval ⟪n+1,b⟫ = q.value.eval ⟪(iterValue s q).eval ⟪n,b⟫,b⟫ := by
  unfold iterValue
  rw [Program.eval_rec_succ]
  simp only [Program.eval_call,Program.eval_pair,Program.acc,Program.par,Program.eval_snd,
    Program.eval_fst,Program.eval_arg,pi₁_pair,pi₂_pair]

def iterG (s q : Wire) := graph3 (iterValue s q)

theorem iterG_models (s q : Wire) (z n b : V) :
    Semiformula.Evalbm V ![z,n,b] (iterG s q) ↔ z = (iterValue s q).eval ⟪n,b⟫ :=
  graph3_eval _ _ _ _

def initCoeff (s q : Wire) : Semisentence ℒₒᵣ 4 :=
  “z b i j. !(s.relation) z 0 b → !(iterG s q) z 0 b”

def stepCoeff (s q : Wire) : Semisentence ℒₒᵣ 4 :=
  “z y n b. !(iterG s q) y n b → !(q.relation) z y b → !(iterG s q) z (n+1) b”

theorem pa_initCoeff (s q : Wire) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' initCoeff s q := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,initCoeff]
  intro j i b z h
  have e : (fun t => FirstOrder.Semiterm.val (standardModel M) ![z,b,i,j] Empty.elim
      (![ #0,‘0’,#1 ] t)) = ![z,0,b] := by
    funext t; fin_cases t <;> simp
  rw [e,s.exactGraph] at h
  rw [e,iterG_models,iter_zero]
  exact h

theorem pa_stepCoeff (s q : Wire) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' stepCoeff s q := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,stepCoeff,tripleSlots]
  intro b n y z h g
  have e : (fun t => FirstOrder.Semiterm.val (standardModel M) ![z,y,n,b] Empty.elim
      (![ #0,‘(#2 + 1)’,#3 ] t)) = ![z,n+1,b] := by
    funext t; fin_cases t <;> simp
  rw [iterG_models] at h
  rw [q.exactGraph,h] at g
  rw [e,iterG_models,iter_succ]
  exact g

attribute [local irreducible] iterG

theorem init_literal (s q : Wire) (z b : V) :
    ((⌜initCoeff s q⌝ : F V 4).subst ![SNum z,SNum b,SNum 0,SNum 0]) =
      (at3 s.relation z 0 b ➝ at3 (iterG s q) z 0 b) := by
  simp [initCoeff,at3,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![SNum z,SNum b,SNum 0,SNum 0]
  exact ⟨reindex s.relation ![(#0 : ClosedSemiterm ℒₒᵣ 4),‘0’,#1] w
      ![SNum z,SNum 0,SNum b] (by intro j; fin_cases j <;> simp [w,zeroSemiterm]; rfl),
    reindex (iterG s q) ![(#0 : ClosedSemiterm ℒₒᵣ 4),‘0’,#1] w
      ![SNum z,SNum 0,SNum b] (by intro j; fin_cases j <;> simp [w,zeroSemiterm]; rfl)⟩

theorem step_literal (s q : Wire) (z y n b : V) :
    ((⌜stepCoeff s q⌝ : F V 4).subst ![SNum z,SNum y,SNum n,SNum b]) =
      (at3 (iterG s q) y n b ➝ at3 q.relation z y b ➝ at3 (iterG s q) z (n+1) b) := by
  simp [stepCoeff,at3,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![SNum z,SNum y,SNum n,SNum b]
  exact ⟨reindex (iterG s q) ![(#1 : ClosedSemiterm ℒₒᵣ 4),#2,#3] w
      ![SNum y,SNum n,SNum b] (by intro j; fin_cases j <;> simp [w]),
    reindex q.relation ![(#0 : ClosedSemiterm ℒₒᵣ 4),#1,#3] w
      ![SNum z,SNum y,SNum b] (by intro j; fin_cases j <;> simp [w]),
    reindex (iterG s q) ![(#0 : ClosedSemiterm ℒₒᵣ 4),‘(#2 + 1)’,#3] w
      ![SNum z,SNum (n+1),SNum b] (by
        intro j; fin_cases j
        · simp [w]
        · apply Bootstrapping.Semiterm.ext
          simp [w,SNum,successorNumeral_succ,Bootstrapping.Arithmetic.one]
        · simp [w])⟩

end
end PropSnd.NumeralRule.NativeD1Wire
