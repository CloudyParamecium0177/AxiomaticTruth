import TruthLib.RigidityArithmeticUpperCutTableStandardScope
import TruthLib.RigidityArithmeticUpperCutTableDescent

/-! The six literal clauses, not a new diagram axiom, give standard
disquotation. The internal substitution vector is arbitrary: under a
quantifier we pass to qVec, not to a fresh numbering of the template. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open SatBlock InternalPrefix.Merge.Normalize

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
set_option maxHeartbeats 1200000
set_option maxRecDepth 1600

def LiteralCS (c : M) (S : M → M → Prop) : Prop :=
  ∀ φ ∈ cutoffCSLeafCodes, @FirstOrder.Semiformula.Evalb L M 0
    (cutFirstInterpretation inferInstance c S) ![] φ

variable {c : M} {S : M → M → Prop}
variable (hc : ∀ k : ℕ, (k : M) ≤ c) (cs : LiteralCS c S)

include cs in
theorem literalCS_falsum : ¬ S (^⊥ : M) 0 := by
  have h := (csBoundedClause_eval c S).mp (cs _ (by simp [cutoffCSLeafCodes])) 0 (^⊥ : M)
    (by simp) (sigmaPullback_bounded (by simp) (by simp))
  simpa using h

include hc cs in
private theorem literalCS_std_bounded {n : ℕ} (φ : ArithmeticSemisentence n)
    (hp : IsBounded (⌜φ⌝ : M)) (v : Fin n → M) (e w : M)
    (hw : IsSemitermVec ℒₒᵣ (n:M) (len e) w)
    (he : termValVec e (n:M) w = matrixToVec v) :
    S (subst ℒₒᵣ w (⌜φ⌝ : M)) e ↔ M ⊧/v φ := by
  have hf := (Language.IsSemisentence.quote (V:=M) φ).isSemiformula
  rw [(csBoundedClause_eval c S).mp (cs _ (by simp [cutoffCSLeafCodes])) e _
      (IsBounded.subst hw hf hp) (oldDiagram_std_scope hc φ hw),
    BoundedSatisfied.subst hw hf hp,he]
  exact boundedSatisfied_quote_iff ((isBounded_quote_iff (V:=M) φ).mp hp) v

include hc cs in
theorem literalCS_std_disquotation {n : ℕ} (φ : ArithmeticSemisentence n) :
    ∀ (v : Fin n → M) (e w : M), IsSemitermVec ℒₒᵣ (n:M) (len e) w →
      termValVec e (n:M) w = matrixToVec v →
      (S (subst ℒₒᵣ w (⌜φ⌝ : M)) e ↔ M ⊧/v φ) := by
  induction φ using FirstOrder.Semiformula.rec' with
  | hverum => exact literalCS_std_bounded hc cs ⊤ ((isBounded_quote_iff _).mpr (by simp))
  | hfalsum => exact literalCS_std_bounded hc cs ⊥ ((isBounded_quote_iff _).mpr (by simp))
  | hrel R v =>
    exact literalCS_std_bounded hc cs (FirstOrder.Semiformula.rel R v)
      ((isBounded_quote_iff _).mpr (by simp))
  | hnrel R v =>
    exact literalCS_std_bounded hc cs (FirstOrder.Semiformula.nrel R v)
      ((isBounded_quote_iff _).mpr (by simp))
  | hand p q ihp ihq =>
    intro v e w hw he
    have hs := oldDiagram_std_scope hc (p ⋏ q) hw
    rw [Sentence.quote_and,substs_and (by simp) (by simp)] at hs ⊢
    refine ((csBooleanClause_eval c S true).mp (cs _ (by simp [cutoffCSLeafCodes]))
      e _ (subst ℒₒᵣ w (⌜p⌝ : M)) (subst ℒₒᵣ w (⌜q⌝ : M)) rfl hs).trans ?_
    simpa [TruthOp] using and_congr (ihp v e w hw he) (ihq v e w hw he)
  | hor p q ihp ihq =>
    intro v e w hw he
    have hs := oldDiagram_std_scope hc (p ⋎ q) hw
    rw [Sentence.quote_or,substs_or (by simp) (by simp)] at hs ⊢
    refine ((csBooleanClause_eval c S false).mp (cs _ (by simp [cutoffCSLeafCodes]))
      e _ (subst ℒₒᵣ w (⌜p⌝ : M)) (subst ℒₒᵣ w (⌜q⌝ : M)) rfl hs).trans ?_
    simpa [TruthOp] using or_congr (ihp v e w hw he) (ihq v e w hw he)
  | hall p ih =>
    intro v e w hw he
    have hs := oldDiagram_std_scope hc (∀¹ p) hw
    rw [Sentence.quote_all,substs_all (by simp)] at hs ⊢
    rw [(csUniversalClause_eval c S).mp (cs _ (by simp [cutoffCSLeafCodes])) e _ _ rfl hs]
    simp only [FirstOrder.Semiformula.Evalb,FirstOrder.Semiformula.eval_all]
    apply forall_congr'
    intro x
    apply ih (x :> v) (x ∷ e) (qVec ℒₒᵣ w)
    · simpa using hw.qVec
    · rw [Nat.cast_succ,termValVec_qVec hw,he]
      rfl
  | hexs p ih =>
    intro v e w hw he
    have hs := oldDiagram_std_scope hc (∃¹ p) hw
    rw [Sentence.quote_ex,substs_ex (by simp)] at hs ⊢
    rw [(csExistentialClause_eval c S).mp (cs _ (by simp [cutoffCSLeafCodes])) e _ _ rfl hs]
    simp only [FirstOrder.Semiformula.Evalb,FirstOrder.Semiformula.eval_ex]
    apply exists_congr
    intro x
    apply ih (x :> v) (x ∷ e) (qVec ℒₒᵣ w)
    · simpa using hw.qVec
    · rw [Nat.cast_succ,termValVec_qVec hw,he]
      rfl

private theorem literal_numeral_values {n : ℕ} (v : Fin n → M) :
    termValVec (0:M) (n:M) (SemitermVec.val (fun i => (𝕹 (v i) : Term M ℒₒᵣ))) =
      matrixToVec v := by
  induction n with
  | zero =>
    simp
    apply nth_ext' 0 (len_termValVec (IsSemitermVec.nil (L := ℒₒᵣ) (0:M)).isUTerm) (by simp)
    simp
  | succ n ih =>
    rw [Nat.cast_succ,SemitermVec.val_succ,matrixToVec_succ,
      termValVec_cons (by simp) (by simp)]
    change termVal 0 (numeral (Matrix.vecHead v)) ∷
      termValVec 0 (n:M) (SemitermVec.val (fun i => (𝕹 (Matrix.vecTail v i) : Term M ℒₒᵣ))) = _
    rw [termVal_numeral,ih]

include hc cs in
theorem literalCS_diagram {K : Language} [Tarski.Structure K M] (oracle : Semisentence K 1)
    (accepts : ∀ p : M, oldDiagram (L:=ℒₒᵣ) (SigmaPullback c 0) S p → oracle.Evalb ![p]) :
    ArithmeticDiagramAccepted (M:=M) oracle := by
  intro n φ v hv
  apply accepts
  refine ⟨elementaryLeaf_sentence ⟨n,φ,v,hv,rfl⟩,?_⟩
  let w : SemitermVec M ℒₒᵣ n 0 := fun i => (𝕹 (v i) : Term M ℒₒᵣ)
  have hw : IsSemitermVec ℒₒᵣ (n:M) 0 w.val := by simpa using w.isSemitermVec
  change SigmaPullback c 0 (subst ℒₒᵣ w.val (⌜φ⌝ : M)) ∧ S (subst ℒₒᵣ w.val (⌜φ⌝ : M)) 0
  exact ⟨oldDiagram_std_scope hc φ hw,
    (literalCS_std_disquotation hc cs φ v 0 w.val (by simpa using hw) (literal_numeral_values v)).mpr hv⟩

end TruthLib.RigidityArithmeticUpper.CutLanguage
