import PropSnd.NumeralRule.PortableGroundTruth
import PropSnd.NumeralRule.PortableOldRawInduction
import PropSnd.NumeralRule.NativeNamedTruthPullback
import PropSnd.NumeralRule.NamedFormulaProgram
import PropSnd.Witness.Interpretation

/-! A literal ground reading in the old native arithmetic language.
Quantification is instantiated at the successor-numeral codes of the
named presentation. The sentence test is inside an arithmetic program:
no bounded definability of the translation is needed. -/
namespace PropSnd.NumeralRule.NativeRankSource
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability PropSnd.Arithmetic.Object
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open NamedEncode ATPortableBounded
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

def groundLanguage (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :
    GroundLanguage V where
  closedTerm := CanonicalClosedTerm
  sentence := NativeClosed
  unary := fun p => IsSemiformula ℒₒᵣ 1 p ∧ shift ℒₒᵣ p = p
  eqn := qqEQ
  neg := neg ℒₒᵣ
  conj := qqAnd
  all := qqAll
  value := CanonicalTermValue.value 0 0
  instantiate := substs1 ℒₒᵣ

theorem closed_eq_inputs {t u : V} (ht : IsSemiterm ℒₒᵣ 0 t)
    (hu : IsSemiterm ℒₒᵣ 0 u) (hc : NativeClosed (qqEQ t u)) :
    CanonicalClosedTerm t ∧ CanonicalClosedTerm u := by
  have hv : IsSemitermVec ℒₒᵣ (2:V) 0 (?[t,u]) := by simp [ht,hu]
  have he := hc.2
  rw [qqEQ,shift_rel LOR_rel_eqIndex hv.isUTerm,qqRel_inj] at he
  have he' := he.2.2
  refine ⟨⟨ht,?_⟩,⟨hu,?_⟩⟩
  · have h := congrArg (fun s : V => s.[0]) he'
    simpa [nth_termShiftVec hv.isUTerm (zero_lt_two : (0:V)<2)] using h
  · have h := congrArg (fun s : V => s.[1]) he'
    simpa [nth_termShiftVec hv.isUTerm (one_lt_two : (1:V)<2)] using h

theorem ground_clauses {S : V → Prop} (g : GroundTruth (groundLanguage V) S) :
    Clauses (nativeTruthPullback S) := by
  refine ⟨⟨nativeTruthPullback_eqn S ?_, nativeTruthPullback_neg S g.neg,
    nativeTruthPullback_and S g.conj⟩,nativeTruthPullback_all S ?_⟩
  · intro t u ht hu hc
    have h := closed_eq_inputs ht hu hc
    exact g.eqn t u h.1 h.2
  · intro p hp hc
    have he := hc.2
    rw [shift_all hp.isUFormula,qqAll_inj] at he
    refine g.all p ⟨hp,he⟩ successorNumeral (fun a => ⟨canonicalClosedTerm_successorNumeral a,?_⟩)
    change CanonicalTermValue.value 0 0 (successorNumeral a) = a
    simp

def readoutP : Program :=
  .call encodeFormulaP (.condEq (.call .sentenceTest .arg) .one .arg (.neg (.eqn .zero .zero)))

theorem readoutP_primrec : Primrec (Native.run readoutP) := Native.run_primrec _

theorem readoutP_exact {S : V → Prop} (g : GroundTruth (groundLanguage V) S)
    (p : V) : nativeTruthPullback S p ↔ S (readoutP.eval p) := by
  have cl := ground_clauses g
  simp only [readoutP, Program.eval_call, Program.eval_arg, Program.eval_condEq,
    Program.eval_one, encodeFormulaP_exact, Code.interp_neg, Code.interp_eqn, Program.eval_zero]
  by_cases hp : Code.Sent p
  · rw [if_pos ((Program.sentencePass p).mpr hp)]
    exact ⟨fun h => h.2, fun h => ⟨hp,h⟩⟩
  · rw [if_neg (fun h => hp ((Program.sentencePass p).mp h))]
    refine ⟨fun h => (hp h.1).elim,fun h => ?_⟩
    have hf : nativeTruthPullback S (Code.neg (Code.eqn 0 0)) :=
      ⟨Code.sentNeg _ Code.sentZeroEq,h⟩
    exact ((cl.neg _ Code.sentZeroEq).mp hf cl.toAtomBool.atomTrue).elim

theorem ground_induction {S : V → Prop} (g : GroundTruth (groundLanguage V) S) :
    IDelta0 (nativeTruthPullback S) := by
  have hi : IDelta0 S := models_inductionRaw_iff.mp
    (PortableBounded.models_old_raw_induction_of_portable S g.induction)
  exact idelta0_transfer readoutP.eval (readoutP_exact g) hi

theorem ground_ct0 {S : V → Prop} (g : GroundTruth (groundLanguage V) S) :
    (expanded (nativeTruthPullback S)).toStruc ⊧* CT0 := by
  let T := nativeTruthPullback S
  letI expV := expanded T
  change V ⊧ₘ* CT0
  refine ModelsTheory.add_iff.mpr ⟨?_,models_inductionRaw_iff.mpr (ground_induction g)⟩
  refine ModelsTheory.add_iff.mpr ⟨ModelsTheory.add_iff.mpr ⟨models_PAL_expanded T,?_⟩,?_⟩
  · exact modelsTheory_iff.mpr fun hσ => by
      rw [Set.mem_singleton_iff.mp hσ]
      exact Standard.satisfies_clauseSentence (ground_clauses g)
  · exact modelsTheory_iff.mpr fun hσ => by
      rw [Set.mem_singleton_iff.mp hσ]
      exact (models_typing T).mpr (fun _ h => h.1)

end
end PropSnd.NumeralRule.NativeRankSource
