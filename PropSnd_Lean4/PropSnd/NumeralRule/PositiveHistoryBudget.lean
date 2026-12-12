import PropSnd.NumeralRule.PositiveHistoryCoveredClauses
import PropSnd.NumeralRule.PositiveHistoryMatrixTruth
import PropSnd.Reflection.FoundationTruthChart

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open PropSnd.Reflection
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 2048
set_option maxHeartbeats 180000

/-- The exact internal-rank, syntax-sensitive conclusion of the finite
choice lemma. It has no hypothesis about the history or its continuation. -/
def InternalChoiceLift (U : V → Prop) : Prop :=
  ∀ k b w a : V, Sent w → (∀ i < len k, Sent (nth k i)) →
    U (Code.neg (Internal.atCode vectorNamedProvability (a+1) k w)) →
    U (exQ 1 (historyMatrix vectorNamedProvability validFormula updateFormula k b w a))

theorem historyWalk_parameters {U : V → Prop} (A : Semisentence ℒₒᵣ 4)
    (s p w k b h : V)
    (walk : TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable)
      s (historyState p w k b 0) h) :
    ∀ i < len h, π₁ (nth h i) = p ∧ π₁ (π₂ (nth h i)) = w := by
  apply paInd
  · arith_def
  · intro _
    simp [walk.2.1,historyState]
  · intro i ih hi
    have prior := ih ((lt_add_one _).trans hi)
    have keep := historyStep_persists U vectorNamedProvability validFormula updateFormula A growthSourceTable
      s _ _ (walk.2.2 i hi)
    exact ⟨keep.1.symm.trans prior.1,keep.2.symm.trans prior.2⟩

theorem historyWalk_state {U : V → Prop} (A : Semisentence ℒₒᵣ 4)
    (s p w k b h : V)
    (walk : TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable)
      s (historyState p w k b 0) h)
    (i : V) (hi : i < len h) :
    nth h i = historyState p w (stateK (nth h i)) (stateB (nth h i)) (stateE (nth h i)) := by
  obtain ⟨hp,hw⟩ := historyWalk_parameters A s p w k b h walk i hi
  obtain ⟨p',w',k',b',e',he⟩ := historyState_decomp (nth h i)
  rw [he] at hp hw ⊢
  simp only [historyState,pi₁_pair,pi₂_pair] at hp hw
  simp [stateK,stateB,stateE,historyState,hp,hw]

private theorem tsub_add_one_of_le {r i : V} (hi : i+1 ≤ r) :
    r-i = (r-(i+1))+1 := by
  have e : (r-(i+1))+(i+1) = r := tsub_add_cancel_of_le hi
  have all : (r-(i+1))+1+i = r := by simpa only [add_assoc,add_comm i 1] using e
  have e' := tsub_add_cancel_of_le ((le_of_lt (lt_add_one i)).trans hi)
  exact add_right_cancel (e'.trans all.symm)

set_option allowUnsafeReducibility true
attribute [local irreducible] vectorNamedProvability historyStep historyChoice historyMatrix

theorem historyStep_preserves_budget {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U) (choice : InternalChoiceLift U)
    (A : Semisentence ℒₒᵣ 4) (s c y a : V)
    (h : TraceStep U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable) s c y)
    (hw : Sent (π₁ (π₂ c))) (hk : ∀ i < len (stateK c), Sent (nth (stateK c) i))
    (aCap : a ≤ π₁ c)
    (prior : U (Code.neg (Internal.atCode vectorNamedProvability (a+1) (stateK c) (π₁ (π₂ c))))) :
    U (Code.neg (Internal.atCode vectorNamedProvability a (stateK y) (π₁ (π₂ y)))) := by
  obtain ⟨p,w,k,b,e,K,B,E,j,v,z,g,d,hc,hy,_,_,_,hJ,hK,_⟩ :=
    (historyStep_read U vectorNamedProvability validFormula updateFormula A growthSourceTable s c y).mp h
  rw [hc] at hw hk aCap prior
  simp only [stateK,historyState,pi₁_pair,pi₂_pair] at hw hk aCap prior
  have source := choice k b w a hw hk prior
  have data := (historyChoice_read U vectorNamedProvability validFormula updateFormula k b w p j v).mp hJ
  have aj : a ≤ j := le_of_not_gt (fun bad => data.2.2.1 a bad aCap source)
  have no := ((historyMatrix_truth cl θ vectorNamedProvability k b w j v).mp data.2.2.2.1).2 a aj
  rw [hy]
  simp only [stateK,historyState,pi₁_pair,pi₂_pair]
  rw [hK]
  exact (cl.neg _ (Internal.sent_atCode vectorNamedProvability a _ _)).mpr no

/-- The manuscript's decreasing rank budget along every actually coded
history, including histories with nonstandard many rows. Θ is used
only on arithmetic row-code function f, not as unrestricted U induction. -/
theorem historyWalk_budget {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U) (choice : InternalChoiceLift U)
    (A : Semisentence ℒₒᵣ 4) (s p w k b h r : V)
    (walk : TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable)
      s (historyState p w k b 0) h)
    (hw : Sent w) (hk : ∀ i < len k, Sent (nth k i))
    (rCap : r ≤ p) (prior : U (Code.neg (Internal.atCode vectorNamedProvability r k w)))
    (n : V) (hn : n < len h) (nr : n ≤ r) :
    U (Code.neg (Internal.atCode vectorNamedProvability (r-n) (stateK (nth h n)) w)) := by
  let f : V → V := fun i => Code.neg (Internal.atCode vectorNamedProvability (r-i) (stateK (nth h i)) w)
  haveI : Language.DefinableFunction₁ ℒₒᵣ f := by
    unfold f stateK Internal.atCode Internal.template
    arith_def
  apply definable_truth_trace θ f (n+1) ?_ n (lt_add_one n)
  intro i hi ih
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · simpa [f,walk.2.1,stateK,historyState] using prior
  · have ji := (lt_succ_iff_le.mp hi)
    have jh := ji.trans_lt hn
    have jr := ji.trans nr
    have hbefore := ih j (lt_add_one j)
    change U (Code.neg (Internal.atCode vectorNamedProvability (r-j) (stateK (nth h j)) w)) at hbefore
    rw [tsub_add_one_of_le jr] at hbefore
    have fields := historyWalk_parameters A s p w k b h walk j ((lt_add_one _).trans jh)
    have fields' := historyWalk_parameters A s p w k b h walk (j+1) jh
    have H := historyStep_preserves_budget cl θ choice A s (nth h j) (nth h (j+1)) (r-(j+1))
      (walk.2.2 j jh) (fields.2 ▸ hw)
      (historyWalk_entries_sent A s p w k b h walk hk j ((lt_add_one _).trans jh))
      (fields.1 ▸ (tsub_le_self.trans rCap)) (fields.2 ▸ hbefore)
    rwa [fields'.2] at H

end PropSnd.NumeralRule.PositiveHistory
