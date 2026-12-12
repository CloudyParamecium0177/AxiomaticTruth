import PropSnd.NumeralRule.NativeNegativeRows
import PropSnd.NumeralRule.NativeNegAtProofPR
import PropSnd.NumeralRule.NativeConsequencePR

/-! Fixed arithmetic package for the successor: no occurrence of the
unknown rank predicate. H below is the *standard rank one* formula. -/
namespace PropSnd.NumeralRule.NativeNegative
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open WitnessVectorBase PositiveHistory NamedEncode NativeFixedNormalize
open NativeDeductive (SG NT RG IG)
open NativeD1Wire (negAtGraph negAtGraph_read)
open NativeD2Literal (link)
open NativeVectorNegativeSeed (rawVectorOne rawVectorOne_eval)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

open private eval_terminal eval_range from PropSnd.NumeralRule.Interpretation
abbrev JA := normalFormula vectorAndGraph
abbrev V0 := normalFormula (stage vectorNamedProvability 0)

def packMatrix : Semisentence ℒₒᵣ 2 :=
  “K i. ∀ w q, !SG w → !negAtGraph q (i+1) K w →
    ∃ x g, !negAtGraph x i K w ∧ !SG x ∧ !NT K q g ∧
    ∀ z, !RG g z → ∃ m,
      (∃ b, !rawVectorOne K b ∧ !SG b ∧ ∃ c, !JA c x b ∧ !link K c z) ∨
      (!NT K w m ∧ ∀ u, !RG m u →
        ∃ b, !SG u ∧ !negAtGraph b i K u ∧ !SG b ∧ ∃ c, !JA c x b ∧ !link K c z)”

def initialMatrix : Semisentence ℒₒᵣ 1 :=
  “K. ∀ w q, !SG w → !negAtGraph q 0 K w → ¬!V0 K w → !rawVectorOne K q”

theorem readS (v : Fin 1 → V) : Semiformula.Evalbm V v SG ↔ Sent (v 0) := by
  rw [normalFormula_eval]; simp

theorem readN (v : Fin 4 → V) :
    Semiformula.Evalbm V v negAtGraph ↔ v 0 = negAt (v 1) (v 2) (v 3) :=
  negAtGraph_read _

theorem readT (v : Fin 3 → V) :
    Semiformula.Evalbm V v NT ↔ Trm (v 0) (v 1) (v 2) := by
  rw [normalFormula_eval]
  exact (congrArg (fun u => Semiformula.Evalbm V u (Internal.terminal vectorNamedProvability))
    (show v = ![v 0,v 1,v 2] by funext j; fin_cases j <;> rfl)).to_iff

theorem readR (v : Fin 2 → V) :
    Semiformula.Evalbm V v RG ↔ ∃ a, v 1 = replace 0 (num a) (v 0) := by
  have e : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  exact (congrArg (fun u => Semiformula.Evalbm V u RG) e).to_iff.trans
    ((normalFormula_eval _ _).trans (eval_range _ _))

theorem readJ (v : Fin 3 → V) :
    Semiformula.Evalbm V v JA ↔ v 0 = Code.and (v 1) (v 2) :=
  (normalFormula_eval _ _).trans (vectorAndGraph_read _)

theorem readH (v : Fin 2 → V) :
    Semiformula.Evalbm V v rawVectorOne ↔ Level VBase 1 (v 0) (v 1) := by
  have e : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  exact (congrArg (fun u => Semiformula.Evalbm V u rawVectorOne) e).to_iff.trans
    ((rawVectorOne_eval _ _).trans (eval_stage vectorNamedProvability 1 _ _))

theorem readZ (v : Fin 2 → V) :
    Semiformula.Evalbm V v V0 ↔ Sent (v 1) ∧ VBase (v 0) (v 1) := by
  have e : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  exact (congrArg (fun u => Semiformula.Evalbm V u V0) e).to_iff.trans
    ((normalFormula_eval _ _).trans (eval_stage vectorNamedProvability 0 _ _))

theorem readL (v : Fin 3 → V) :
    Semiformula.Evalbm V v link ↔ Sent (v 2) ∧ VBase (v 0) (Code.imp (v 1) (v 2)) :=
  NativeD2Literal.link_read v

theorem paInitial : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' initialMatrix := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' initialMatrix)
  simp [initialMatrix,readS,readN,readZ,readH]
  intro K w hs hn
  exact NativeVectorNegativeSeed.vectorZero_negative K w (hn hs)

theorem paPack : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' packMatrix := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] (∀' ∀' packMatrix)
  simp [packMatrix,readS,readN,readT,readR,readJ,readH,readL]
  intro i K w _
  refine ⟨sent_neg _ _ _,mat i K w,terminal_row i K w,?_⟩
  intro m
  have sz := sentInstance (sent_mat i K w) m
  refine ⟨m,?_⟩
  by_cases ht : Trm K w m
  · refine Or.inr ⟨ht,?_⟩
    intro t
    exact ⟨sentInstance ((eval_terminal _ _ _ _).mp ht).2.1 t,sent_neg _ _ _,sz,
      right_transfer i K w m _ ⟨t,rfl⟩⟩
  · exact Or.inl ⟨negTest K w m,test_rankOne K w m ht,test_sent _ _ _,sz,left_transfer i K w m⟩

end
end PropSnd.NumeralRule.NativeNegative
