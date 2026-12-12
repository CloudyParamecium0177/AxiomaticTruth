import PropSnd.Witness.ContextOuterGraph
import PropSnd.Hilbert.Completeness

namespace PropSnd.Witness.ContextSelector
set_option maxHeartbeats 50000
set_option maxRecDepth 300
open private valGraph from PropSnd.Arithmetic.Theory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Arithmetic.Object PropSnd.Hilbert.Object
open Code ContextIteration
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def iterateInput : Program :=
  iterateP (.fst (.snd .arg)) (.fst .arg) (.snd (.snd .arg))

def replaceTermInput : Program :=
  Program.replaceTerm (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))

def onlyZeroFormula : Semisentence ℒₒᵣ 1 :=
  “C. ∀ x r, ¬x = 0 → !(ternaryApp replaceTermInput) C x r C”

@[simp] theorem eval_onlyZero (v : Fin 1 → V) :
    Semiformula.Evalbm V v onlyZeroFormula ↔ OnlyVariable 0 (v 0) := by
  simp [onlyZeroFormula, OnlyVariable, replaceTermInput]
  constructor <;> intro h x r hx <;> exact (h x r hx).symm

@[simp] theorem eval_iterateInput (v : Fin 4 → V) :
    Semiformula.Evalbm V v (ternaryApp iterateInput) ↔ v 0 = iter 0 (v 2) (v 1) (v 3) := by
  simp [iterateInput]

@[simp] private theorem vEval (v : Fin 2 → V) :
    Semiformula.Evalbm V v valueF ↔ v 0 = value (v 1) := by
  simpa only [← Matrix.fun_eq_vec_two (v := v)] using eval_valueF (v 0) (v 1)

@[simp] private theorem cEval (v : Fin 1 → V) :
    Semiformula.Evalbm V v closedTermF ↔ Code.ClosedTerm (v 0) := by
  simpa only [← Matrix.fun_eq_vec_one (v := v)] using eval_closedTermF (v 0)

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem wEval (ω : Semisentence ℒₒᵣ 1) (v : Fin 1 → V) :
    Semiformula.Evalbm V v ω ↔ Wof ω (v 0) := by
  change Semiformula.Evalbm V v ω ↔ Semiformula.Evalbm V ![v 0] ω
  rw [← Matrix.fun_eq_vec_one (v := v)]

def endDistinct : Semisentence ℒₒᵣ 3 :=
  “C u b. ∃ q p r v w, !(Program.factor.graph.val) q b ∧
    !(ternaryApp iterateInput) p b C u ∧ !(ternaryApp iterateInput) r (b+q) C u ∧
    !valueF v p ∧ !valueF w r ∧ ¬v = w”

@[simp] theorem eval_endDistinct (v : Fin 3 → V) :
    Semiformula.Evalbm V v endDistinct ↔
      value (iter 0 (v 0) (v 2) (v 1)) ≠
        value (iter 0 (v 0) (v 2+factorial (v 2)) (v 1)) := by
  simp [endDistinct, (Program.impl (V := V) Program.factor).spec.iff, factorial, iterateInput]

def choicesLocal (ω : Semisentence ℒₒᵣ 1) : Semisentence ℒₒᵣ 4 :=
  “C u e b. !onlyZeroFormula C ∧ !closedTermF u ∧ !endDistinct C u b ∧
    (∀ i < b, ∀ t v, !(ternaryApp iterateInput) t i C u → !nthDef v e i →
      (!ω t ∧ !valueF v t ∧ ∀ w, !ω w → !valueF v w → w = t))”

private theorem choicesLocal_eval (ω : Semisentence ℒₒᵣ 1) (C u e b : V) :
    Semiformula.Evalbm V ![C,u,e,b] (choicesLocal ω) ↔
    OnlyVariable 0 C ∧ Code.ClosedTerm u ∧
      value (iter 0 C b u) ≠ value (iter 0 C (b+factorial b) u) ∧
      (∀ i < b, Wof ω (iter 0 C i u)) ∧
      (∀ i < b, value (iter 0 C i u) = nth e i) ∧
      (∀ i < b, ∀ w, Wof ω w → value w = nth e i → w = iter 0 C i u) := by
  simp [choicesLocal, iterateInput, wEval ω]
  intro h₁ h₂ h₃
  constructor
  · intro hh
    exact ⟨(fun i hi => (hh i hi).1), (fun i hi => (hh i hi).2.1.symm),
      fun i hi w hw hv => (hh i hi).2.2 w hw hv.symm⟩
  · rintro ⟨hh,hv,huq⟩
    exact fun i hi => ⟨hh i hi,(hv i hi).symm,fun w hw hwv => huq i hi w hw hwv.symm⟩

/-- An explicit PA sentence expressing the arithmetic choice obligations
in the literal context theorem. -/
def choicesAx (ω : Semisentence ℒₒᵣ 1) (choice : OuterGraph.Graph) : Sentence ℒₒᵣ :=
  “∀ b C u e p c, 0 < b → !pairDef p u e → !pairDef c C p → !choice c b →
    !(choicesLocal ω) C u e b”

theorem choicesAx_models (ω : Semisentence ℒₒᵣ 1) (choice : OuterGraph.Graph)
    (ht : ProvablyFunctional choice) :
    V ⊧ₘ choicesAx ω choice ↔ ChoiceSpec (Wof (V := V) ω) choice := by
  have hchoice (v : Fin 2 → V) :
      Semiformula.Evalbm V v choice ↔ v 0 = fnOf choice (v 1) := by
    simpa only [← Matrix.fun_eq_vec_two (v := v)] using fnOf_spec ht (v 1) (v 0)
  have hlocal (b C u e p c : V) :
      (fun i => Semiterm.val (standardModel V) ![c,p,e,u,C,b] Empty.elim
        (![(#4 : Semiterm ℒₒᵣ Empty 6),#3,#2,#5] i)) = ![C,u,e,b] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases with
          | zero => rfl
          | succ i => exact i.elim0
  simp [models_iff, choicesAx, ChoiceSpec, hchoice, hlocal, choicesLocal_eval]
  constructor
  · intro h b hb C u e hh
    exact h b C u e _ _ hb rfl rfl hh.symm
  · intro h b C u e p c hb hp hc hh
    exact h b hb C u e (hh.symm.trans (hc.trans (congrArg (fun p => ⟪C,p⟫) hp)))

/-- Assignment form of propositional soundness, with the same atom codes and
the same original truth predicate as in the Hilbert form. -/
def assignmentSnd : Sentence L :=
  “∀ f, !(lift sentenceDef) f → !(lift Complete.valPropDef) f → !tr f”

private theorem assignmentSnd_model (T : V → Prop) :
    (expanded T).toStruc ⊧ assignmentSnd ↔ SndH T := by
  letI expV := expanded T
  change V ⊧ₘ assignmentSnd ↔ _
  simp [models_iff, assignmentSnd, expV, SndH]
  constructor
  · intro h f hf hp
    exact h f hf ((Complete.appendixB hf).mpr hp)
  · intro h f hf hp
    exact h f hf ((Complete.appendixB hf).mp hp)

theorem context_original_assignment_equivalence (ω : Semisentence ℒₒᵣ 1)
    (hW : WitnessClassAx ω) (cg : OuterGraph.Graph) (ht : ProvablyFunctional cg)
    (hChoice : 𝗣𝗔 ⊢ choicesAx ω cg) (φ : Sentence L) :
    (CTminusW ω + {assignmentSnd}) ⊢ φ ↔ CT0W ω ⊢ φ := by
  have h1 : (CTminusW ω + {assignmentSnd}) ⊢ φ ↔ (CTminusW ω + {sndH}) ⊢ φ := by
    apply provable_iff_of_models ((PAL_sub_CTminusW ω).trans Set.subset_union_left)
      ((PAL_sub_CTminusW ω).trans Set.subset_union_left) _ φ
    intro M _ _ T
    letI expM := expanded T
    have h : M ⊧ₘ* ({assignmentSnd} : Theory L) ↔ M ⊧ₘ* ({sndH} : Theory L) := by
      rw [modelsTheory_iff,modelsTheory_iff]
      simp only [Set.mem_singleton_iff, forall_eq]
      exact (assignmentSnd_model T).trans (models_sndH T).symm
    change M ⊧ₘ* (CTminusW ω + {assignmentSnd}) ↔ M ⊧ₘ* (CTminusW ω + {sndH})
    exact ModelsTheory.add_iff.trans ((and_congr_right (fun _ => h)).trans ModelsTheory.add_iff.symm)
  exact h1.trans (context_deductiveEquivalence ω hW cg ht
    (fun M _ _ => (choicesAx_models (V := M) ω cg ht).mp
      (models_of_provable (inferInstanceAs (M ⊧ₘ* 𝗣𝗔)) hChoice)) φ)

end PropSnd.Witness.ContextSelector
