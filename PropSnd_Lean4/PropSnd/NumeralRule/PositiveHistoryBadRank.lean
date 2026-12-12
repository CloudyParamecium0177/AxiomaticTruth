import PropSnd.NumeralRule.PositiveHistoryVectorParityCT0
import PropSnd.NumeralRule.WitnessVectorJointLogic
import PropSnd.NumeralRule.WitnessVectorSound

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The last-rule payload at rank i+1, with i the predecessor index.
This is a semantic condition on the actual Internal.atCode and native
vector checker, not a new truth notion or a claim about a request code. -/
def BadRank (U : V → Prop) (K i w m : V) : Prop :=
  Sent w ∧ ¬ U w ∧ Sent (allQ 0 m) ∧
    (∀ x, U (Internal.atCode vectorNamedProvability i K (replace 0 (num x) m))) ∧
    VBase K (imp (allQ 0 m) w)

theorem badRank_from_positive {U : V → Prop} (cl : Clauses U) (K i w : V)
    (sw : Sent w) (no : ¬ U w) (yes : U (Internal.atCode vectorNamedProvability (i+1) K w)) :
    ∃ m, BadRank U K i w m := by
  have H := (Internal.truth_atCode_last cl vectorNamedProvability i K w sw
    (vector_base_vacuous_terminal sw K)).mp yes
  obtain ⟨m,hm,hprem,hterm⟩ := H
  exact ⟨m,sw,no,hm,hprem,hterm⟩

theorem badRank_step {U : V → Prop} (ct : (expanded U).toStruc ⊧* CT0) (cl : Clauses U)
    (K i w m : V) (hk : ∀ r < len K, Sent (nth K r) ∧ U (nth K r))
    (bad : BadRank U K (i+1) w m) :
    ∃ a m', BadRank U K i (replace 0 (num a) m) m' := by
  obtain ⟨hw,notW,hm,rows,pr⟩ := bad
  have term := vector_named_finite_reflection ct hk (sentImp _ _ hm hw) pr
  have notAll : ¬ U (allQ 0 m) := fun h => notW ((cl.toAtomBool.impl hm hw).mp term h)
  have witness : ∃ a, ¬ U (replace 0 (num a) m) := by
    by_contra! no
    exact notAll ((cl.allQ _ _ hm).mpr no)
  obtain ⟨a,hn⟩ := witness
  obtain ⟨m',hm'⟩ := badRank_from_positive cl K i _ (sentInstance hm a) hn (rows a)
  exact ⟨a,m',hm'⟩

/-- Here n really is an external natural number; no nonstandard recursion
on the truth predicate is used. The exhausted descent uses n=3. -/
theorem badRank_not_standard {U : V → Prop} (ct : (expanded U).toStruc ⊧* CT0) (cl : Clauses U)
    (K w m : V) (hk : ∀ r < len K, Sent (nth K r) ∧ U (nth K r))
    (n : ℕ) : ¬ BadRank U K (n : V) w m := by
  rintro ⟨hw,notW,hm,rows,pr⟩
  have h : U (Internal.atCode vectorNamedProvability ((n : V)+1) K w) :=
    (Internal.truth_atCode_succ cl vectorNamedProvability (n:V) K w).mpr
      (Or.inr ⟨hw,m,hm,rows,pr⟩)
  exact notW (Internal.generated_sound cl vectorNamedProvability K
    (fun z hz pr => vector_named_finite_reflection ct hk hz pr) (n+1) w (by simpa using h))

end PropSnd.NumeralRule.PositiveHistory
