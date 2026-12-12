import PropSnd.NumeralRule.PositiveHistoryCompatibility
import PropSnd.NumeralRule.PositiveHistoryMatrixTruth
import PropSnd.NumeralRule.WitnessVectorConflict

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
open PropSnd.NumeralRule.WitnessTable PropSnd.NumeralRule.WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem historyChoice_no_target {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U) (k b w p j v : V)
    (hw : Sent w)
    (hc : Semiformula.Eval (expanded U) ![k,b,w,p,j,v] Empty.elim
      (historyChoice vectorNamedProvability validFormula updateFormula)) :
    ¬ VBase (updateP.eval ⟪k,⟪b,v⟫⟫) w := by
  intro bad
  have h := ((historyChoice_read U vectorNamedProvability validFormula updateFormula k b w p j v).mp hc).2.2.2.1
  have hbad := ((historyMatrix_truth cl θ vectorNamedProvability k b w j v).mp h).2 0 (zero_le _)
  apply hbad
  simpa only [Nat.cast_zero] using
    (Internal.truth_atCode_standard cl vectorNamedProvability 0 _ w).mpr ⟨hw,bad⟩

theorem historyChoice_not_complementary_entries {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U) (k b w p j v a : V)
    (hw : Sent w)
    (hc : Semiformula.Eval (expanded U) ![k,b,w,p,j,v] Empty.elim
      (historyChoice vectorNamedProvability validFormula updateFormula))
    (hp : hasEntry (updateP.eval ⟪k,⟪b,v⟫⟫) a)
    (hn : hasEntry (updateP.eval ⟪k,⟪b,v⟫⟫) (Code.neg a)) : False :=
  historyChoice_no_target cl θ k b w p j v hw hc (vector_base_of_complementary_entries hp hn)

/-- On two actual first-cover traces with the same start, the truth
decision for every sentence in the smaller requested prefix agrees.
No existence of either trace, or of any terminal successful table, is
hypothesized beyond the explicit concrete inputs. -/
theorem historyWalk_terminal_sign_agrees {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (single : HistoryMajorantSingle (V:=V) A)
    (s t p w k₀ b₀ h h' i i' k k' b b' e e' j j' v v' a : V)
    (st : s ≤ t) (hw : Sent w)
    (hs : TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable)
      s (historyState p w k₀ b₀ 0) h)
    (ht : TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable)
      t (historyState p w k₀ b₀ 0) h')
    (hi : i+1 = len h) (hi' : i'+1 = len h')
    (he : nth h i = historyState p w k b e)
    (he' : nth h' i' = historyState p w k' b' e')
    (hb : s ≤ b) (hb' : t ≤ b')
    (hc : Semiformula.Eval (expanded U) ![k,b,w,p,j,v] Empty.elim
      (historyChoice vectorNamedProvability validFormula updateFormula))
    (hc' : Semiformula.Eval (expanded U) ![k',b',w,p,j',v'] Empty.elim
      (historyChoice vectorNamedProvability validFormula updateFormula))
    (ha : a ≤ s) (hsa : Sent a) :
    bit v a = 1 ↔ bit v' a = 1 := by
  obtain ⟨hp,hq⟩ := historyWalk_terminal_later_hasEntry ind vectorNamedProvability A single
    s t p w k₀ b₀ h h' i i' k k' b b' e e' j j' v v' a st hs ht hi hi' he he' hb hb' hc hc' ha hsa
  constructor
  · intro hh
    by_contra H
    rw [if_pos hh] at hp
    rw [if_neg H] at hq
    exact historyChoice_not_complementary_entries cl θ _ _ _ _ _ _ _ hw hc' hp hq
  · intro hh
    by_contra H
    rw [if_neg H] at hp
    rw [if_pos hh] at hq
    exact historyChoice_not_complementary_entries cl θ _ _ _ _ _ _ _ hw hc' hq hp

end PropSnd.NumeralRule.PositiveHistory
