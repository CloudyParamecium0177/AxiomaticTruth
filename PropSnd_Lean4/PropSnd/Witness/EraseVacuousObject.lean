import PropSnd.Witness.EraseVacuousProof
import PropSnd.Witness.SatInterp

/-! The full numeral CT₀ theory interprets into the nonvacuous theory with empty-premise
soundness. In the source theory values of the original predicate off sentences are free. -/
namespace PropSnd.Witness.EraseVacuous
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness
open private eval_lift from PropSnd.Arithmetic.Theory
open private models_single from PropSnd.Witness.Interpretation

def predicate : Semisentence L 1 := “e. ∃ y, !(lift sentenceProg.graph.val) y e ∧ !tr y”

theorem eval_predicate {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (T : V → Prop) :
    predOf T predicate = truth T := by
  funext x
  apply propext
  unfold predOf predicate truth
  simp [(Program.impl (V := V) sentenceProg).spec.iff, Program.eval]

private theorem models_fullCT0 {W : Type} [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] {T : W → Prop}
    (cl : Clauses (truth T)) (typ : Typing (truth T)) (hs : SndH T)
    (φ : Sentence L) (hφ : CT0 ⊢ φ) : (expanded (truth T)).toStruc ⊧ φ := by
  letI := expanded (truth T)
  have hm : (expanded (truth T)).toStruc ⊧* CTSnd :=
    ModelsTheory.add_iff.mpr ⟨models_CTminus_old.mpr ⟨cl,typ⟩,
      models_single (M := W) ((models_sndH _).mpr (sound hs))⟩
  exact models_of_provable (M := W) hm ((Entailment.Equiv.iff.mp CTSnd_equiv_CT0 φ).mpr hφ)

theorem interpretCT0 (φ : Sentence L) (hφ : CT0 ⊢ φ) : CSndNV ⊢ substT predicate φ := by
  apply proveInNV CbaseNV_sub_CSndNV
  intro W _ _ T cl hm
  rw [models_substT, eval_predicate]
  exact models_fullCT0 (numeralClauses cl) (fun _ => typing cl.toAtomBool)
    ((models_sndH T).mp (hm.models_set (Or.inr (Set.mem_singleton _)))) φ hφ

/-- The closed-term version uses REG only for the passage to numeral witnesses. -/
theorem interpretCT0Term (φ : Sentence L) (hφ : CT0 ⊢ φ) :
    CTtermMinusNV + {sndH} + {regSentence} ⊢ substT predicate φ := by
  apply proveInTermNV (Set.subset_union_left.trans Set.subset_union_left)
  intro W _ _ T cl _ hm
  rw [models_substT, eval_predicate]
  exact models_fullCT0 (termNVToNumeral cl
    (models_regSentence.mp (hm.models_set (Or.inr (Set.mem_singleton _)))))
    (fun _ => typing cl.toAtomBool)
    ((models_sndH T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _))))) φ hφ

theorem arithmeticTransfer (σ : Sentence ℒₒᵣ) (h : CT0 ⊢ lift σ) : CSndNV ⊢ lift σ := by
  simpa only [substT_lift] using interpretCT0 _ h

end PropSnd.Witness.EraseVacuous
