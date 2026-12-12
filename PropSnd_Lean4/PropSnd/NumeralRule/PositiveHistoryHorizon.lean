import PropSnd.NumeralRule.PositiveHistoryGrowthUse
import PropSnd.NumeralRule.PositiveHistoryBadRankCode
import PropSnd.NumeralRule.PositiveHistoryBudget
import PropSnd.NumeralRule.PositiveHistoryHorizonChart

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 240000
open private tsub_add_one_of_le from PropSnd.NumeralRule.PositiveHistoryBudget
set_option allowUnsafeReducibility true
attribute [local irreducible] historyStep vectorNamedProvability badRankCodeP

theorem historyWalk_bound_mono {U : V → Prop} (A : Semisentence ℒₒᵣ 4)
    (s q h j : V)
    (walk : TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable) s q h) :
    ∀ i < len h, j ≤ i → stateB (nth h j) ≤ stateB (nth h i) := by
  apply paInd
  · unfold stateB
    arith_def
  · intro _ he
    have e : j=0 := le_antisymm he (zero_le _)
    subst j
    exact le_rfl
  · intro i ih hi hj
    rcases lt_or_eq_of_le hj with before | rfl
    · have h := historyStep_rises U vectorNamedProvability validFormula updateFormula A growthSourceTable
        s _ _ (walk.2.2 i hi)
      exact (ih ((lt_add_one i).trans hi) (lt_succ_iff_le.mp before)).trans (le_of_lt h)
    · exact le_rfl




/-- Exact source semantics needed of one padded query and its decoding.
It concerns literal syntax of a single query at any genuine bad triple;
there is no history-existence or induction premise. -/
def PaddedDescentRequest (U : V → Prop) (K : V) (G : Program) : Prop :=
  ∀ i w m : V, BadRank U K (i+1) w m →
    Sent (exQ 1 (requestMatrix G K i w m)) ∧ U (exQ 1 (requestMatrix G K i w m)) ∧
      ∀ a, U (replace 1 (num a) (requestMatrix G K i w m)) →
        ∃ w' m', w' ≤ a ∧ m' ≤ a ∧ BadRank U K i w' m' ∧
          exQ 1 (requestMatrix G K (i-1) w' m') ≤ a

set_option maxHeartbeats 1400000 in
/-- Rows 0 and 1 of the actual walked trace serve to bound the initial
request and obtain its witness. Row 2 already carries the first bad
triple. At row R+2 its predecessor index is the external standard 3. -/
theorem historyWalk_no_exhausted_descent {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* PropSnd.Hilbert.Object.CT0) (cl : Clauses U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (G : Program) (s q h R K start W C : V)
    (walk : TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable) s q h)
    (hk : ∀ x < len K, Sent (nth K x) ∧ U (nth K x))
    (boundRows : ∀ j ≤ R+2, stateB (nth h j) ≤ W)
    (hC : ∀ i ≤ R+3, ∀ w ≤ W, ∀ m ≤ W, badRankCode K i w m ≤ C)
    (dom : ∀ g a, Semiformula.Evalbm V ![stateB (nth h 0),g,a,s] A → exQ 1 start ≤ a)
    (initSent : Sent (exQ 1 start)) (initTrue : U (exQ 1 start))
    (initDecode : ∀ a, U (replace 1 (num a) start) →
      ∃ w m, w ≤ a ∧ m ≤ a ∧ BadRank U K (R+3) w m ∧ exQ 1 (requestMatrix G K (R+2) w m) ≤ a)
    (request : PaddedDescentRequest U K G) :
    ¬ R+2 < len h := by
  intro reaches
  have two : (2:V) ≤ R+2 := by simp
  have oneTwo : (1:V) < 2 := by exact_mod_cast (by decide : (1:ℕ)<2)
  have first : (1:V) < len h := lt_trans oneTwo (two.trans_lt reaches)
  have second : (2:V) < len h := two.trans_lt reaches
  have step₀ : TraceStep U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable)
      s (nth h 0) (nth h 1) := by simpa only [zero_add] using (walk.2.2 0 (by simpa only [zero_add] using first))
  have step₁ : TraceStep U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable)
      s (nth h 1) (nth h 2) := by
    simpa only [one_add_one_eq_two] using (walk.2.2 1 (by simpa only [one_add_one_eq_two] using second))
  have hQuery : exQ 1 start < stateB (nth h 1) :=
    historyStep_bound_of_majorant A s _ _ _ step₀ dom
  obtain ⟨u,hu,huU⟩ := historyStep_bounds_existential A s _ _ 1 start step₁ hQuery.le initSent initTrue
  obtain ⟨w,m,wu,mu,initial,hQ⟩ := initDecode u huU
  obtain ⟨bits,hbits⟩ := raw_bounded_truth_table ind C
  let B := fun n : V => stateB (nth h (n+2))
  let T := fun n w m : V => badRankCode K ((R-n)+3) w m
  let Q := fun n w m : V => exQ 1 (requestMatrix G K ((R-n)+2) w m)
  have Wbound (n : V) (hn : n ≤ R) : B n ≤ W := boundRows _ (add_le_add_right hn 2)
  have Cbound (n w m : V) (hn : n ≤ R) (hw : w ≤ B n) (hm : m ≤ B n) : T n w m ≤ C :=
    hC _ (add_le_add_right tsub_le_self 3) w (hw.trans (Wbound n hn)) m (hm.trans (Wbound n hn))

  have all : ∀ n ≤ R, ∃ w m, w ≤ B n ∧ m ≤ B n ∧ Sent w ∧ nth bits (T n w m) = 1 ∧
      Q n w m ≤ B n := by
    refine paInd (checkedDescent_arith G K R h bits) ?_ ?_
    · intro _
      have hw : w ≤ B 0 := by simpa [B] using wu.trans hu.le
      have hm : m ≤ B 0 := by simpa [B] using mu.trans hu.le
      have c := (badRankCode_read cl _ _ _ _).mp initial
      refine ⟨w,m,hw,hm,c.1,(hbits _ (Cbound 0 w m (zero_le _) hw hm)).mp ?_,?_⟩
      · simpa [T] using c.2
      · simpa [B,Q] using hQ.trans hu.le
    · intro n ih hn
      have hn0 : n ≤ R := (lt_add_one n).le.trans hn
      obtain ⟨w,m,hw,hm,hs,hbit,hquery⟩ := ih hn0
      have current := (badRankCode_read cl K ((R-n)+3) w m).mpr
        ⟨hs,(hbits _ (Cbound n w m hn0 hw hm)).mpr hbit⟩
      have rstep : ((R-n)+3) = ((R-n)+2)+1 := by
        rw [add_assoc]
        congr 1
      have current' := request ((R-n)+2) w m (rstep ▸ current)
      have jnext : (n+2)+1 = (n+1)+2 := by ac_rfl
      have nr : (n+2)+1 < len h := by rw [jnext]; exact (add_le_add_right hn 2).trans_lt reaches
      obtain ⟨a,ha,haU⟩ := historyStep_bounds_existential A s _ _ 1 _ (walk.2.2 (n+2) nr)
        hquery current'.1 current'.2.1
      have ha' : a ≤ B (n+1) := by unfold B; rw [←jnext]; exact ha.le
      obtain ⟨w',m',ww,mm,new,newQ⟩ := current'.2.2 a haU
      have eq : (R-n)+2 = (R-(n+1))+3 := by
        rw [tsub_add_one_of_le hn]
        rw [add_assoc]
        congr 1
        exact_mod_cast (by decide : (1:ℕ)+2=3)
      rw [eq] at new newQ
      have decr : (R-(n+1))+3-1 = (R-(n+1))+2 := by
        have hnum : (3:V) = 2+1 := by exact_mod_cast (by decide : (3:ℕ)=2+1)
        rw [hnum, ←add_assoc, add_tsub_cancel_right]
      rw [decr] at newQ
      have check := (badRankCode_read cl _ _ _ _).mp new
      refine ⟨w',m',ww.trans ha',mm.trans ha',check.1,
        (hbits _ (Cbound (n+1) w' m' hn (ww.trans ha') (mm.trans ha'))).mp check.2,newQ.trans ha'⟩
  obtain ⟨w,m,hw,hm,hs,yes,_⟩ := all R le_rfl
  apply badRank_not_standard ct cl K w m hk 3
  have a := (badRankCode_read cl K ((R-R)+3) w m).mpr ⟨hs,(hbits _ (Cbound R w m le_rfl hw hm)).mpr yes⟩
  simpa only [tsub_self,zero_add,Nat.cast_ofNat] using a

end PropSnd.NumeralRule.PositiveHistory
