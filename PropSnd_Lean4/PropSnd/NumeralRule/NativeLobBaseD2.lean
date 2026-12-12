import PropSnd.NumeralRule.NativeRankConsequence
import PropSnd.NumeralRule.NativeLobBaseIntrospection

/-! Exact arithmetical distribution for the generated rank-zero checker. -/
namespace PropSnd.NumeralRule.NativeLobBaseD2
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode
open NativeFixedNormalize NativeRankConsequence
open scoped LO.FirstOrder.Arithmetic
noncomputable section

def impProgram : Program := .imp (.fst .arg) (.snd .arg)
def impGraph : Semisentence ℒₒᵣ 3 := binaryApp impProgram

private abbrev N0 : Semisentence ℒₒᵣ 2 := normalFormula (stage namedProvability 0)
private abbrev I0 : Semisentence ℒₒᵣ 3 := normalFormula impGraph
private abbrev S0 : Semisentence ℒₒᵣ 1 := normalFormula sentenceDef

def rankZeroD2 : Sentence ℒₒᵣ :=
  “∀ K p q r, !S0 q → !I0 r p q → !N0 K r → !N0 K p → !N0 K q”

theorem paRankZeroD2 : (𝗣𝗔 : ArithmeticTheory) ⊢ rankZeroD2 := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [rankZeroD2,models_iff]
  intro K p q r hq hI hR hP
  have eI : (fun i => FirstOrder.Semiterm.val (standardModel M) ![r,q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 4), #2,#1] i)) = ![r,p,q] := by
    funext i
    fin_cases i <;> rfl
  have eP : (fun i => FirstOrder.Semiterm.val (standardModel M) ![r,q,p,K] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4), #2] i)) = ![K,p] := by
    funext i
    fin_cases i <;> rfl
  have eR : (fun i => FirstOrder.Semiterm.val (standardModel M) ![r,q,p,K] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4), #0] i)) = ![K,r] := by
    funext i
    fin_cases i <;> rfl
  have eQ : (fun i => FirstOrder.Semiterm.val (standardModel M) ![r,q,p,K] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 4), #1] i)) = ![K,q] := by
    funext i
    fin_cases i <;> rfl
  rw [eI] at hI
  rw [eR] at hR
  rw [eP] at hP
  rw [eQ]
  have er : r = imp p q := by
    have h := (normalFormula_eval impGraph ![r,p,q]).mp hI
    simpa [impGraph,impProgram] using h
  have hq' : Sent q := by
    have h := (normalFormula_eval sentenceDef (fun _ : Fin 1 => q)).mp hq
    simpa using h
  have hR' := (eval_stage namedProvability 0 K r).mp ((normalFormula_eval _ _).mp hR)
  have hP' := (eval_stage namedProvability 0 K p).mp ((normalFormula_eval _ _).mp hP)
  apply (normalFormula_eval _ _).mpr
  apply (eval_stage namedProvability 0 K q).mpr
  exact ⟨hq',named_mp (er ▸ hR'.2) hP'.2⟩

end
end PropSnd.NumeralRule.NativeLobBaseD2
