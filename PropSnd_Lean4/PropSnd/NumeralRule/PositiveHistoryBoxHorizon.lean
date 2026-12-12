import PropSnd.NumeralRule.PositiveHistoryHorizon

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
open private tsub_add_one_of_le from PropSnd.NumeralRule.PositiveHistoryBudget
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 550000
set_option allowUnsafeReducibility true
attribute [local irreducible] historyStep vectorNamedProvability badRankCodeP
/-- Rows 0 and 1 of the actual walked trace serve to bound the initial
request and obtain its witness. Row 2 already carries the first bad
triple. At row R+2 its predecessor index is the external standard 3. -/
theorem historyWalk_no_exhausted_box_descent {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* PropSnd.Hilbert.Object.CT0) (cl : Clauses U)
    (ind : (expanded U).toStruc ⊧ PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (A : Semisentence ℒₒᵣ 4) (G decode firstDecode : Program) (s q h R K start W C : V)
    (walk : TraceWalk U (historyStep vectorNamedProvability validFormula updateFormula A growthSourceTable) s q h)
    (hk : ∀ x < len K, Sent (nth K x) ∧ U (nth K x))
    (boundRows : ∀ j ≤ R+2, stateB (nth h j) ≤ W)
    (hC : ∀ i ≤ R+3, ∀ w ≤ W, ∀ m ≤ W, badRankCode K i w m ≤ C)
    (dom : ∀ g a, Semiformula.Evalbm V ![stateB (nth h 0),g,a,s] A → exQ 1 start ≤ a)
    (initSent : Sent (exQ 1 start)) (initTrue : U (exQ 1 start))
    (rank0 : R+3 ≤ stateB (nth h 0))
    (initDecode : ∀ u, U (replace 1 (num u) start) →
      BadRank U K (R+3) (π₁ (firstDecode.eval u)) (π₂ (firstDecode.eval u)))
    (firstBox : ∀ b g a u, stateB (nth h 0) ≤ b → u ≤ g → Semiformula.Evalbm V ![b,g,a,s] A →
      π₁ (firstDecode.eval u) ≤ a ∧ π₂ (firstDecode.eval u) ≤ a ∧
        exQ 1 (requestMatrix G K (R+2) (π₁ (firstDecode.eval u)) (π₂ (firstDecode.eval u))) ≤ a)
    (request : ∀ i w m : V, BadRank U K (i+1) w m →
      Sent (exQ 1 (requestMatrix G K i w m)) ∧ U (exQ 1 (requestMatrix G K i w m)) ∧
      ∀ u, U (replace 1 (num u) (requestMatrix G K i w m)) →
        let d := decode.eval ⟪i,⟪w,⟪m,u⟫⟫⟫
        BadRank U K i (π₁ d) (π₂ d))
    (box : ∀ b g a i w m u, stateB (nth h 0) ≤ b → i ≤ b → w ≤ b → m ≤ b → u ≤ g →
      Semiformula.Evalbm V ![b,g,a,s] A →
      let d := decode.eval ⟪i,⟪w,⟪m,u⟫⟫⟫
      π₁ d ≤ a ∧ π₂ d ≤ a ∧ exQ 1 (requestMatrix G K (i-1) (π₁ d) (π₂ d)) ≤ a) :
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
  obtain ⟨g0,a0,u,hu,_,ha0,hA0,huU⟩ := historyStep_query_budget A s _ _ 1 start step₁ hQuery.le initSent initTrue
  let w := π₁ (firstDecode.eval u)
  let m := π₂ (firstDecode.eval u)
  have initial := initDecode u huU
  obtain ⟨wu,mu,hQ⟩ := firstBox _ g0 a0 u (historyWalk_bound_mono A s q h 0 walk 1 first (zero_le _)) hu hA0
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
      have hw : w ≤ B 0 := by simpa [B] using wu.trans ha0.le
      have hm : m ≤ B 0 := by simpa [B] using mu.trans ha0.le
      have c := (badRankCode_read cl _ _ _ _).mp initial
      refine ⟨w,m,hw,hm,c.1,(hbits _ (Cbound 0 w m (zero_le _) hw hm)).mp ?_,?_⟩
      · simpa [T] using c.2
      · simpa only [B,Q,tsub_zero,zero_add] using hQ.trans ha0.le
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
      obtain ⟨g,a,u,hu,_,ha,hA,huU⟩ := historyStep_query_budget A s _ _ 1 _ (walk.2.2 (n+2) nr)
        hquery current'.1 current'.2.1
      have ha' : a ≤ B (n+1) := by unfold B; rw [←jnext]; exact ha.le
      have bmon : stateB (nth h 0) ≤ B n :=
        historyWalk_bound_mono A s q h 0 walk (n+2) ((lt_add_one _).trans nr) (zero_le _)
      have num : (2:V) ≤ 3 := by exact_mod_cast (by decide : (2:ℕ)≤3)
      have ix : (R-n)+2 ≤ B n :=
        ((add_le_add_right tsub_le_self 2).trans (add_le_add_left num R)).trans (rank0.trans bmon)
      let out := decode.eval ⟪(R-n)+2,⟪w,⟪m,u⟫⟫⟫
      let w' := π₁ out
      let m' := π₂ out
      have new := current'.2.2 u huU
      obtain ⟨ww,mm,newQ⟩ := box _ g a _ w m u bmon ix hw hm hu hA
      have eq : (R-n)+2 = (R-(n+1))+3 := by
        rw [tsub_add_one_of_le hn]
        rw [add_assoc]
        congr 1
        exact_mod_cast (by decide : (1:ℕ)+2=3)
      change BadRank U K ((R-n)+2) w' m' at new
      change exQ 1 (requestMatrix G K ((R-n)+2-1) w' m') ≤ a at newQ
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
