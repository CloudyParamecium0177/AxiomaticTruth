import PropSnd.Hilbert.IteratedSelector
import PropSnd.Hilbert.ProgressionObject

namespace PropSnd.Hilbert.IteratedSelector
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert.Object
open PropSnd.Hilbert.Progression

open private goodAtDef eval_goodAtDef from PropSnd.Hilbert.ProgressionObject

def powerSentence : Sentence L :=
  “∀ i a, !(lift expDef.val) a i → !goodAtDef a”

theorem models_powerSentence {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (T : V → Prop) :
    (expanded T).toStruc ⊧ powerSentence ↔ PowerRegularity T := by
  letI expV := expanded T
  change V ⊧ₘ powerSentence ↔ _
  simp [powerSentence, models_iff, expV, eval_goodAtDef, PowerRegularity, exp_defined_deltaZero.iff]

def CTtermPSPower : Theory L := CTtermPS + {powerSentence}

theorem CTtermPSPower_proves_propRef : CTtermPSPower ⊢ propRefH :=
  proveInTerm (Set.subset_union_left.trans Set.subset_union_left) _ fun _ _ _ T cl _ hm =>
    (models_propRefH T).mpr (propRef_of_powerRegularity cl
      ((models_sndH T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
      ((models_powerSentence T).mp (hm.models_set (Or.inr (Set.mem_singleton _)))))

theorem CTtermPSRef_proves_power : CTtermPSRef ⊢ powerSentence :=
  proveInTerm (Set.subset_union_left.trans Set.subset_union_left) _ fun _ _ _ T cl _ hm =>
    (models_powerSentence T).mpr fun i =>
      goodAt_of_propRef cl.toAtomBool
        ((models_propRefH T).mp (hm.models_set (Or.inr (Set.mem_singleton _)))) (Exp.exp i)

theorem CTtermPSPower_equiv_CTtermPSRef : CTtermPSPower ≊ CTtermPSRef := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ (hσ | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CTtermPSRef_proves_power
  · apply weakerThan_of_axioms
    rintro σ (hσ | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CTtermPSPower_proves_propRef

theorem CTtermPSPower_equiv_CT0term : CTtermPSPower ≊ CT0term :=
  CTtermPSPower_equiv_CTtermPSRef.trans
    (CTtermPSProg_equiv_CTtermPSRef.symm.trans CTtermPSProg_equiv_CT0term)

end PropSnd.Hilbert.IteratedSelector
