import PropSnd.NumeralRule.FinitePremiseReverse
import PropSnd.NumeralRule.FinitePAProofSound

/-! An explicit arithmetic recursive proof code for deriving the conjunction
of all initial entries of the actual internal listed extension. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance paDeltaFiniteConjProof : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def conjunctionProofBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y k. ∃ v, !qqVerumDef v ∧ ∃ s, !insertDef s v 0 ∧ !verumIntroGraph y s”
  succ := .mkSigma “y d j K.
    ∃ p, !znthDef p K j ∧ ∃ q, !conjunctionGraph q K j ∧
    ∃ c, !qqAndDef c p q ∧ ∃ s, !insertDef s c 0 ∧
    ∃ t, !insertDef t p 0 ∧ ∃ a, !axmGraph a t p ∧
    ∃ u, !insertDef u p s ∧ ∃ v, !insertDef v q s ∧
    ∃ l, !wkRuleGraph l u a ∧ ∃ r, !wkRuleGraph r v d ∧ !andIntroGraph y s p q l r”

def conjunctionProofConstruction : PR.Construction V conjunctionProofBlueprint where
  zero _ := verumIntro ({^⊤} : V)
  succ K j d :=
    let p := znth (K 0) j
    conjProofCode p (conjunction (K 0) j) (axm {p} p) d
  zero_defined := .mk fun v => by simp [conjunctionProofBlueprint,singleton_eq_insert,emptyset_def]
  succ_defined := .mk fun v => by
    simp [conjunctionProofBlueprint,conjProofCode,singleton_eq_insert,emptyset_def]

def conjunctionProof (K j : V) : V := conjunctionProofConstruction.result ![K] j

@[simp] theorem conjunctionProof_zero (K : V) :
    conjunctionProof K 0 = verumIntro ({^⊤}:V) := by simp [conjunctionProof,conjunctionProofConstruction]

@[simp] theorem conjunctionProof_succ (K j : V) :
    conjunctionProof K (j+1) =
      conjProofCode (znth K j) (conjunction K j) (axm {znth K j} (znth K j)) (conjunctionProof K j) := by
  simp [conjunctionProof,conjunctionProofConstruction]

def conjunctionProofGraph : 𝚺₁.Semisentence 3 :=
  conjunctionProofBlueprint.resultDef |>.rew (Rew.subst ![#0,#2,#1])

instance conjunctionProof_defined : 𝚺₁-Function₂ (conjunctionProof : V → V → V) via conjunctionProofGraph :=
  .mk fun v => by
    simp [conjunctionProofGraph,conjunctionProof,conjunctionProofConstruction.result_defined_iff,
      Matrix.constant_eq_singleton]

instance conjunctionProof_definable : 𝚺₁-Function₂ (conjunctionProof : V → V → V) :=
  conjunctionProof_defined.to_definable

theorem conjunctionProof_ok (K : V) (hK : Seq K) (hf : ∀ j < lh K, IsFormula ℒₒᵣ (znth K j)) :
    ∀ i ≤ lh K, Proof K (conjunctionProof K i) (conjunction K i) := by
  intro i
  induction i using paInd
  · haveI : 𝚫₁-Predicate[V] (Derivation K) := definable_derivation K
    unfold Proof
    arith_def
  case z =>
    intro _
    rw [conjunctionProof_zero,conjunction_zero]
    refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simp,?_⟩⟩
    exact .inr (.inl ⟨_,rfl,by simp⟩)
  case step i ih =>
    intro hl
    have hlt := lt_of_lt_of_le (lt_add_one i) hl
    rw [conjunctionProof_succ,conjunction_succ]
    exact conjProofCode_ok (hf i hlt) (conjunction_formula _ hf i hlt.le)
      (proof_listed (hf i hlt) ⟨hK,i,hlt,rfl⟩) (ih hlt.le)

theorem finite_deduction_reverse_code {K d w : V} (hs : Seq K) (hw : IsFormula ℒₒᵣ w)
    (hK : ∀ j < lh K, IsFormula ℒₒᵣ (znth K j))
    (hd : (𝗣𝗔 : ArithmeticTheory).Proof d (neg ℒₒᵣ (fullConjunction K) ^⋎ w)) :
    Proof K (mpProofCode (fullConjunction K) w d (conjunctionProof K (lh K))) w :=
  mpProofCode_ok (conjunction_formula K hK _ le_rfl) hw (native_PA_proof_in_extension hd)
    (conjunctionProof_ok K hs hK _ le_rfl)

end
end PropSnd.NumeralRule.FinitePAProof
