import PropSnd.Hilbert.ProgressionWrong
import PropSnd.Hilbert.TermTheories

namespace PropSnd.Hilbert.Progression
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert.Object
open Code

open private eqGraph valGraph closedTermDef from PropSnd.Arithmetic.Theory
open private foldP from PropSnd.Hilbert.ProgressionForward

private def subTermGraph : Semisentence ℒₒᵣ 4 :=
  ternaryApp (Program.replaceTerm (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg)))

private def onlyZeroDef : Semisentence ℒₒᵣ 1 :=
  “t. ∀ v r u, v ≠ 0 → !subTermGraph u v r t → u = t”

private def impGraph : Semisentence ℒₒᵣ 3 :=
  binaryApp (Program.imp (.fst .arg) (.snd .arg))

private def rowsDef : Semisentence ℒₒᵣ 1 :=
  “s. ∀ n, !lenDef n s → ∀ i < n, ∀ z, !nthDef z s i →
    ∃ p q r u e e', !onlyZeroDef p ∧ !onlyZeroDef q ∧ !onlyZeroDef r ∧ !onlyZeroDef u ∧
      !eqGraph e p q ∧ !eqGraph e' r u ∧ !impGraph z e e'”

private def instFoldGraph : Semisentence ℒₒᵣ 3 :=
  let s := Program.fst .arg
  let t := Program.snd .arg
  binaryApp (.replace .zero t (.call foldP (.pair (.length s) s)))

private def numGraph : Semisentence ℒₒᵣ 2 := (Program.num .arg).graph.val

private def goodAtDef : Semisentence L 1 :=
  “a. ∀ t s t' f f', !(lift closedTermDef) t → !(lift valGraph) a t →
    !(lift rowsDef) s → !(lift numGraph) t' a → !(lift instFoldGraph) f s t →
    !(lift instFoldGraph) f' s t' → (!tr f ↔ !tr f')”

/-- The single object-language progression regularity sentence of §5.3. -/
def progressionSentence : Sentence L :=
  “∀ d, 0 < d → ∃ h k, 0 < k ∧ ∀ i < d, !goodAtDef (h + k*i)”

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

@[simp] private theorem eval_subTermGraph (v : Fin 4 → V) :
    Semiformula.Evalbm V v subTermGraph ↔ v 0 = replaceTerm (v 1) (v 2) (v 3) := by
  simp [subTermGraph]

@[simp] private theorem eval_onlyZeroDef (v : Fin 1 → V) :
    Semiformula.Evalbm V v onlyZeroDef ↔ OnlyZero (v 0) := by
  simp [onlyZeroDef, OnlyZero]

@[simp] private theorem eval_impGraph (v : Fin 3 → V) :
    Semiformula.Evalbm V v impGraph ↔ v 0 = imp (v 1) (v 2) := by simp [impGraph]

@[simp] private theorem eval_rowsDef (v : Fin 1 → V) :
    Semiformula.Evalbm V v rowsDef ↔ Rows (v 0) := by
  simp [rowsDef, Rows, eqGraph]

@[simp] private theorem eval_instFoldGraph (v : Fin 3 → V) :
    Semiformula.Evalbm V v instFoldGraph ↔ v 0 = replace 0 (v 2) (fold (v 1) (len (v 1))) := by
  simp [instFoldGraph, fold]

@[simp] private theorem eval_numGraph (v : Fin 2 → V) :
    Semiformula.Evalbm V v numGraph ↔ v 0 = num (v 1) := by simp [numGraph, (Program.impl (V := V) (Program.num .arg)).spec.iff]

open private eval_lift from PropSnd.Arithmetic.Theory
private theorem eval_goodAtDef (T : V → Prop) (v : Fin 1 → V) :
    Semiformula.Eval (expanded T) v Empty.elim goodAtDef ↔ GoodAt T (v 0) := by
  simp [goodAtDef, GoodAt, eval_lift, valGraph, (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff, value, Program.eval]
  refine ⟨fun h t s ht hv hs => h t s _ _ _ ht hv.symm hs rfl rfl rfl, ?_⟩
  intro h t s t' q q' ht hv hs et eq eq'
  subst t'; subst q; subst q'
  exact h t s ht hv.symm hs

theorem models_progressionSentence (T : V → Prop) :
    (expanded T).toStruc ⊧ progressionSentence ↔ ProgressionRegularity T := by
  letI expV := expanded T
  change V ⊧ₘ progressionSentence ↔ _
  simp [progressionSentence, models_iff, expV, eval_goodAtDef, ProgressionRegularity]

def CTtermPS : Theory L := CTtermMinus + {sndH}
def CTtermPSProg : Theory L := CTtermPS + {progressionSentence}
def CTtermPSRef : Theory L := CTtermPS + {propRefH}

theorem CTtermPSProg_proves_propRef : CTtermPSProg ⊢ propRefH :=
  proveInTerm (Set.subset_union_left.trans Set.subset_union_left) _ fun _ _ _ T cl _ hm =>
    (models_propRefH T).mpr (propRef_of_progressionRegularity cl
      ((models_sndH T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
      ((models_progressionSentence T).mp (hm.models_set (Or.inr (Set.mem_singleton _)))))

theorem CTtermPSRef_proves_progression : CTtermPSRef ⊢ progressionSentence :=
  proveInTerm (Set.subset_union_left.trans Set.subset_union_left) _ fun _ _ _ T cl _ hm =>
    (models_progressionSentence T).mpr (progressionRegularity_of_propRef cl.toAtomBool
      ((models_propRefH T).mp (hm.models_set (Or.inr (Set.mem_singleton _)))))

theorem CTtermPSProg_equiv_CTtermPSRef : CTtermPSProg ≊ CTtermPSRef := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ (hσ | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CTtermPSRef_proves_progression
  · apply weakerThan_of_axioms
    rintro σ (hσ | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CTtermPSProg_proves_propRef

theorem CTtermPSProg_proves_inductionRaw (p : BFormula (k+1)) :
    CTtermPSProg ⊢ inductionSentenceRaw p :=
  proveInTerm (Set.subset_union_left.trans Set.subset_union_left) _ fun _ _ _ T cl typ hm =>
    (models_inductionSentenceRaw T p).mpr fun e initial step =>
      Reflection.inductionRaw_of_propRef ⟨cl.neg,cl.and⟩
        (propRef_of_progressionRegularity cl
          ((models_sndH T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
          ((models_progressionSentence T).mp (hm.models_set (Or.inr (Set.mem_singleton _)))))
        typ p (packV e) initial step

theorem CT0term_proves_progression : CT0term ⊢ progressionSentence :=
  proveInTerm CTtermMinus_sub_0 _ fun _ _ _ T cl _ hm =>
    (models_progressionSentence T).mpr (progressionRegularity_of_propRef cl.toAtomBool
      (propRefH_of_induction_boolean ⟨cl.neg,cl.and⟩ (thetaInduction_of_modelsRaw
        (hm.models_set (Or.inr ⟨⟨4,thetaB⟩,rfl⟩)))))

theorem CTtermPSProg_equiv_CT0term : CTtermPSProg ≊ CT0term := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ ((hσ | hσ) | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CT0term_proves_sndH
    · rw [Set.mem_singleton_iff.mp hσ]; exact CT0term_proves_progression
  · apply weakerThan_of_axioms
    rintro σ (hσ | ⟨⟨k,p⟩,rfl⟩)
    · exact Entailment.by_axm _ (Or.inl (Or.inl hσ))
    · exact CTtermPSProg_proves_inductionRaw p

end PropSnd.Hilbert.Progression
