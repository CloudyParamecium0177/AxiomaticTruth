import PropSnd.NumeralRule.NativeExistentialObject

/-! Object PA certificates for the bidirectional syntax translation.
All equalities are equalities of codes, not equivalences under truth. -/
namespace PropSnd.NumeralRule.NativeExistential
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness Code PositiveHistory

theorem pa_dual_twice :
    𝗣𝗔 ⊢ (“∀ p q r, !dualP.graph.val q p → !dualP.graph.val r q → r = p” : Sentence ℒₒᵣ) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,(Program.impl (V:=M) dualP).spec.iff]
  exact dual_twice

theorem pa_dual_sent :
    𝗣𝗔 ⊢ (“∀ p q, !dualP.graph.val q p → (!sentenceDef q ↔ !sentenceDef p)” : Sentence ℒₒᵣ) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,(Program.impl (V:=M) dualP).spec.iff]
  exact dual_sent

theorem pa_dual_replace :
    𝗣𝗔 ⊢ (“∀ x r p q d e, !(ternaryApp subProg) q x r p →
      !dualP.graph.val d p → !dualP.graph.val e q → !(ternaryApp subProg) e x r d” :
        Sentence ℒₒᵣ) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,(Program.impl (V:=M) dualP).spec.iff]
  rintro x r p _ _ _ rfl rfl rfl
  exact dual_replace x r p

theorem pa_dual_simul :
    𝗣𝗔 ⊢ (“∀ xs ts p q d e, !simulGraph q xs ts p →
      !dualP.graph.val d p → !dualP.graph.val e q → !simulGraph e xs ts d” :
        Sentence ℒₒᵣ) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,(Program.impl (V:=M) dualP).spec.iff]
  rintro x r p _ _ _ rfl rfl rfl
  exact dual_simul x r p

end PropSnd.NumeralRule.NativeExistential
