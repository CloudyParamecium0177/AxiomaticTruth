import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.WitnessVectorJointLogic
import PropSnd.NumeralRule.PositiveHistoryD3NativeTemplates
import PropSnd.NumeralRule.PositiveHistoryOpenConsequenceZero

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Definability
open WitnessVectorBase NamedEncode NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def vectorAndGraph : Semisentence ℒₒᵣ 3 :=
  binaryApp (Program.conj (.fst .arg) (.snd .arg))

theorem vectorAndGraph_read (v : Fin 3 → V) :
    Semiformula.Evalbm V v vectorAndGraph ↔ v 0 = Code.and (v 1) (v 2) := by
  simp [vectorAndGraph,interp_conj]

private abbrev vzero : Semisentence ℒₒᵣ 2 := normalFormula (stage vectorNamedProvability 0)
private abbrev vS : Semisentence ℒₒᵣ 1 := normalFormula sentenceDef
private abbrev vJ : Semisentence ℒₒᵣ 3 := normalFormula vectorAndGraph
private abbrev vI : Semisentence ℒₒᵣ 3 := normalFormula vectorImpGraph

def rankZeroAndBody : Semisentence ℒₒᵣ 4 :=
  “r q p K. !vJ r p q → !vzero K p → !vzero K q → !vzero K r”

def rankZeroD2Body : Semisentence ℒₒᵣ 4 :=
  “r q p K. !vS q → !vI r p q → !vzero K r → !vzero K p → !vzero K q”

private theorem zero_eval (K p : V) :
    Semiformula.Evalbm V ![K,p] vzero ↔ Sent p ∧ VBase K p := by
  exact (normalFormula_eval _ _).trans (eval_stage vectorNamedProvability 0 K p)

private theorem mapSlots {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (v : Fin 4 → V) (a b : Fin 4) :
    (fun i => FirstOrder.Semiterm.val (standardModel V) v Empty.elim
      (![ (#a : ClosedSemiterm ℒₒᵣ 4), #b] i)) = ![v a,v b] := by
  funext i; fin_cases i <;> rfl

theorem paRankZeroVectorAnd : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' rankZeroAndBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' rankZeroAndBody)
  simp [rankZeroAndBody,mapSlots,normalFormula_eval]
  intro K p q r hJ hP hQ
  have e : (fun i => FirstOrder.Semiterm.val (standardModel M) ![r,q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 4),#2,#1] i)) = ![r,p,q] := by
    funext i; fin_cases i <;> rfl
  rw [e,vectorAndGraph_read] at hJ
  change r = Code.and p q at hJ
  subst r
  have hp := (eval_stage vectorNamedProvability 0 K p).mp hP
  have hq := (eval_stage vectorNamedProvability 0 K q).mp hQ
  exact (eval_stage vectorNamedProvability 0 K (Code.and p q)).mpr
    ⟨sentAnd _ _ hp.1 hq.1,vector_base_and hp.2 hq.2⟩

theorem paRankZeroVectorD2 : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' rankZeroD2Body := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' rankZeroD2Body)
  simp [rankZeroD2Body,mapSlots,normalFormula_eval]
  intro K p q r hS hI hR hP
  have ei : (fun i => FirstOrder.Semiterm.val (standardModel M) ![r,q,p,K] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 4),#2,#1] i)) = ![r,p,q] := by
    funext i; fin_cases i <;> rfl
  rw [ei,vectorImpGraph_read] at hI
  change r = Code.imp p q at hI
  subst r
  have hR' := (eval_stage vectorNamedProvability 0 K (Code.imp p q)).mp hR
  have hP' := (eval_stage vectorNamedProvability 0 K p).mp hP
  exact (eval_stage vectorNamedProvability 0 K q).mpr ⟨hS,vector_base_mp hR'.2 hP'.2⟩

private theorem mapSlots₃ {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] {k : ℕ}
    (v : Fin k → M) (a b c : Fin k) :
    (fun i => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
      (![ (#a : ClosedSemiterm ℒₒᵣ k), #b,#c] i)) = ![v a,v b,v c] := by
  funext i; fin_cases i <;> rfl

private theorem mapSlots₂ {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] {k : ℕ}
    (v : Fin k → M) (a b : Fin k) :
    (fun i => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
      (![ (#a : ClosedSemiterm ℒₒᵣ k), #b] i)) = ![v a,v b] := by
  funext i; fin_cases i <;> rfl

def vectorConstantTerminal : Sentence ℒₒᵣ :=
  “∀ K p, !sentenceDef p → !(Internal.terminal vectorNamedProvability) K p p”

open private eval_terminal from PropSnd.NumeralRule.Interpretation in
theorem paVectorConstantTerminal : (𝗣𝗔 : ArithmeticTheory) ⊢ vectorConstantTerminal := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] vectorConstantTerminal
  simp [vectorConstantTerminal,mapSlots₃]
  intro K p hp
  exact (eval_terminal _ K p p).mpr
    ⟨hp,sent_all (fun x r _ => hp x r),vector_base_vacuous_terminal hp K⟩

def vectorConstantRange : Sentence ℒₒᵣ :=
  “∀ p u, !sentenceDef p → !Internal.inRange p u → u = p”

open private eval_range from PropSnd.NumeralRule.Interpretation in
theorem paVectorConstantRange : (𝗣𝗔 : ArithmeticTheory) ⊢ vectorConstantRange := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] vectorConstantRange
  simp [vectorConstantRange,mapSlots₂]
  intro p u hp hu
  obtain ⟨x,hx⟩ := (eval_range p u).mp hu
  exact hx.trans (hp 0 (num x))

def vectorAndTerminal : Sentence ℒₒᵣ :=
  “∀ K p q r m n s, !vectorAndGraph r p q → !vectorAndGraph s m n →
    !(Internal.terminal vectorNamedProvability) K p m →
    !(Internal.terminal vectorNamedProvability) K q n →
    !(Internal.terminal vectorNamedProvability) K r s”

open private eval_terminal from PropSnd.NumeralRule.Interpretation in
open private all_matrix_only from PropSnd.NumeralRule.WitnessVectorDeduction in
theorem paVectorAndTerminal : (𝗣𝗔 : ArithmeticTheory) ⊢ vectorAndTerminal := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] vectorAndTerminal
  simp [vectorAndTerminal,mapSlots₃]
  intro K p q r m n s hr hs hp hq
  rw [vectorAndGraph_read] at hr hs
  change r = Code.and p q at hr
  change s = Code.and m n at hs
  subst r; subst s
  rw [eval_terminal] at hp hq ⊢
  have hS : Sent (allQ 0 (Code.and m n)) := by
    apply sent_all
    intro x t hx
    rw [sub_and,all_matrix_only hp.2.1 x t hx,all_matrix_only hq.2.1 x t hx]
  exact ⟨sentAnd _ _ hp.1 hq.1,hS,vector_base_terminal_join hS hp.2.2 hq.2.2⟩

def vectorAndRange : Sentence ℒₒᵣ :=
  “∀ m n s v, !vectorAndGraph s m n → !matrixTest m → !matrixTest n → !Internal.inRange s v →
    ∃ u w, !Internal.inRange m u ∧ !Internal.inRange n w ∧ !vectorAndGraph v u w ∧
      !sentenceDef u ∧ !sentenceDef w”

open private eval_range from PropSnd.NumeralRule.Interpretation in
theorem paVectorAndRange : (𝗣𝗔 : ArithmeticTheory) ⊢ vectorAndRange := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] vectorAndRange
  simp [vectorAndRange,mapSlots₂,mapSlots₃]
  intro m n s v hs hm hn hv
  rw [vectorAndGraph_read] at hs
  change s = Code.and m n at hs
  subst s
  obtain ⟨x,hx⟩ := (eval_range (Code.and m n) v).mp hv
  rw [sub_and] at hx
  refine ⟨replace 0 (num x) m,?_,replace 0 (num x) n,?_,?_,?_,?_⟩
  · exact (eval_range _ _).mpr ⟨x,rfl⟩
  · exact (eval_range _ _).mpr ⟨x,rfl⟩
  · exact (vectorAndGraph_read _).mpr hx
  · exact sentInstance hm x
  · exact sentInstance hn x

end
end PropSnd.NumeralRule.PositiveHistory
