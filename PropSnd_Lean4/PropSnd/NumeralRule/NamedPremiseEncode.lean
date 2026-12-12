import PropSnd.NumeralRule.NamedNativeTerminal
import PropSnd.NumeralRule.FinitePAProof

namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def encodeFormulaGraph : 𝚺₁.Semisentence 2 :=
  .mkSigma “y p. ∃ t r, !tableGraph t p ∧ !rowGraph r p t ∧ !pi₁Def y r”

instance encodeFormula_defined : 𝚺₁-Function₁ (encodeFormula : V → V) via encodeFormulaGraph :=
  .mk fun v => by simp [encodeFormulaGraph,encodeFormula,formulaPair,row_defined.iff,table_defined.iff]

def premiseBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “y K. y = 0”
  succ := .mkSigma “y s j K. ∃ p q, !znthDef p K j ∧ !encodeFormulaGraph q p ∧ !seqConsDef y s q”

def premiseConstruction : PR.Construction V premiseBlueprint where
  zero _ := ∅
  succ v j s := s ⁀' encodeFormula (znth (v 0) j)
  zero_defined := .mk fun v => by simp [premiseBlueprint,emptyset_def]
  succ_defined := .mk fun v => by simp [premiseBlueprint,encodeFormula_defined.iff]

def premisePrefix (K j : V) : V := premiseConstruction.result ![K] j

theorem premisePrefix_zero (K : V) : premisePrefix K 0 = ∅ := by
  simp [premisePrefix,premiseConstruction]

theorem premisePrefix_succ (K j : V) :
    premisePrefix K (j+1) = premisePrefix K j ⁀' encodeFormula (znth K j) := by
  simp [premisePrefix,premiseConstruction]

def premisePrefixGraph : 𝚺₁.Semisentence 3 :=
  premiseBlueprint.resultDef |>.rew (Rew.subst ![#0,#2,#1])

instance premisePrefix_defined : 𝚺₁-Function₂ (premisePrefix : V → V → V) via premisePrefixGraph :=
  .mk fun v => by simp [premisePrefixGraph,premisePrefix,premiseConstruction.result_defined_iff,Matrix.constant_eq_singleton]

instance premisePrefix_definable : 𝚺₁-Function₂ (premisePrefix : V → V → V) := premisePrefix_defined.to_definable
instance encodeFormula_definable : 𝚺₁-Function₁ (encodeFormula : V → V) := encodeFormula_defined.to_definable

theorem premisePrefix_exact (K j : V) :
    Seq (premisePrefix K j) ∧ lh (premisePrefix K j) = j ∧
      ∀ i < j, znth (premisePrefix K j) i = encodeFormula (znth K i) := by
  induction j using paInd
  · arith_def
  case z => simp [premisePrefix_zero]
  case step j ih =>
    rw [premisePrefix_succ]
    have hs := ih.1.seqCons (encodeFormula (znth K j))
    have hl : lh (premisePrefix K j ⁀' encodeFormula (znth K j)) = j+1 := by simp [ih.1,ih.2.1]
    refine ⟨hs,hl,?_⟩
    intro i hi
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | heq
    · have hp := ih.1.znth (by simpa [ih.2.1] using h)
      have hmem := Seq.subset_seqCons (premisePrefix K j) (encodeFormula (znth K j)) hp
      exact (hs.znth_eq_of_mem hmem).trans (ih.2.2 _ h)
    · subst i
      exact hs.znth_eq_of_mem (by simpa only [ih.2.1] using Seq.mem_seqCons (premisePrefix K j) (encodeFormula (znth K j)))

def encodePremises (K : V) := premisePrefix K (lh K)

theorem encodePremises_exact (K : V) :
    Seq (encodePremises K) ∧ lh (encodePremises K) = lh K ∧
      ∀ i < lh K, znth (encodePremises K) i = encodeFormula (znth K i) := premisePrefix_exact K (lh K)

theorem listed_encodePremises (K p : V) :
    FinitePAProof.Listed (encodePremises K) p ↔ ∃ i < lh K, p = encodeFormula (znth K i) := by
  unfold FinitePAProof.Listed
  simp only [(encodePremises_exact K).1,true_and,(encodePremises_exact K).2.1]
  exact ⟨fun ⟨i,hi,e⟩ => ⟨i,hi,e.trans ((encodePremises_exact K).2.2 i hi)⟩,
    fun ⟨i,hi,e⟩ => ⟨i,hi,e.trans ((encodePremises_exact K).2.2 i hi).symm⟩⟩

/-- A single fixed arithmetic formula for the chosen native proof checker on
the codes translated from the old named presentation. -/
def namedProvability : Semisentence ℒₒᵣ 2 :=
  “K w. ∃ j k q, !lhDef j K ∧ !premisePrefixGraph k K j ∧
    !encodeFormulaGraph q w ∧ !FinitePAProof.provabilityFormula k q”

theorem namedProvability_exact (v : Fin 2 → V) :
    Semiformula.Evalbm V v namedProvability ↔
      FinitePAProof.Provable (encodePremises (v 0)) (encodeFormula (v 1)) := by
  simp [namedProvability,FinitePAProof.provabilityFormula_exact,
    premisePrefix_defined.iff,encodeFormula_defined.iff,encodePremises]

end
end PropSnd.NumeralRule.NamedEncode
