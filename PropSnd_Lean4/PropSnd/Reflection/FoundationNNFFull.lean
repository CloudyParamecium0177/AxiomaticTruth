import PropSnd.Reflection.FoundationTruthChart
import PropSnd.Reflection.FoundationQuantDualStep
import PropSnd.Reflection.FoundationFormulaScope

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open Code
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1200000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

instance finalNamedSlots_def : Language.DefinablePred ℒₒᵣ (FinalNamedSlots : V → Prop) := by
  unfold FinalNamedSlots Code.variableTerm
  arith_def

private def Eligible (r B p w : V) : Prop :=
  len w + p ≤ r ∧ IsSemiformula ℒₒᵣ (len w) p ∧ FinalNamedSlots w ∧ ∀ i < len w, w.[i] ≤ B

private instance eligible_def (r B : V) :
    Language.DefinableRel ℒₒᵣ (Eligible r B) := by
  unfold Eligible
  arith_def

private def scopeBound (r B : V) := ((r+B) + r + 1)*4 + (B+1)

open private subFormulaTest from PropSnd.Arithmetic.Legality in
private theorem scope_of_eligible {r B p w q : V} (hw : Eligible r B p w)
    (hk : IsUFormula ℒₒᵣ q) (hq : q ≤ (r+B)) :
    ∀ x t, scopeBound r B ≤ x →
      Code.replace x t (foundationEnvFormula w q) = foundationEnvFormula w q := by
  intro x t hx
  have hl : len w ≤ r := le_trans le_self_add hw.1
  have hbound : (q+len w+1)*4 ≤ x :=
    le_trans (mul_le_mul_of_nonneg_right (add_le_add_right (add_le_add hq hl) 1) (by simp))
      (le_trans le_self_add hx)
  have hB : B < x :=
    lt_of_lt_of_le (lt_of_lt_of_le (by simp : B < B+1) (by unfold scopeBound; exact le_add_self)) hx
  have hs : ∀ i, Code.replaceTerm x 0 w.[i] = w.[i] := by
    intro i
    by_cases hi : i < len w
    · obtain ⟨y,_,hy⟩ := hw.2.2.1 i hi
      have small : y ≤ w.[i] := by
        rw [hy]
        unfold Code.variableTerm
        have hy' : y * (1:V) ≤ y * 4 :=
          mul_le_mul_of_nonneg_left (by simp) (zero_le y)
        exact (by simpa using hy'.trans (le_self_add : y*4 ≤ y*4+1))
      have hne : y ≠ x := (lt_of_le_of_lt (small.trans (hw.2.2.2 i hi)) hB).ne
      simp [hy,hne]
    · rw [nth_lt_len (le_of_not_gt hi)]
      simp
  exact subFormulaTest _ _ _ (Or.inl (foundationEnvFormula_above q hk w x hbound hs))

open scoped Classical in
private noncomputable def exactRow (r B p w : V) : V :=
  if Eligible r B p w then oldBoundClosure (scopeBound r B) (foundationNNFOpen w p) else zeroEq

private instance exactRow_def (r B : V) :
    Language.DefinableFunction₂ ℒₒᵣ (exactRow r B) := by
  let g := scopeBound r B
  let z : V := zeroEq
  let G (a p w : V) := (Eligible r B p w ∧ a = oldBoundClosure g (foundationNNFOpen w p)) ∨
    (¬Eligible r B p w ∧ a = z)
  have d : Language.DefinableRel₃ ℒₒᵣ G := by
    unfold G
    arith_def
  apply d.of_iff
  intro v
  classical
  by_cases h : Eligible r B (v 1) (v 2)
  · simp [G, exactRow, h, g]
  · simp [G, exactRow, h, z]

private theorem eligible_cap {r B p w : V} (h : Eligible r B p w) :
    w ≤ repeatVec B r := by
  have hle : len w ≤ r := le_trans le_self_add h.1
  have hw := len_repeatVec_of_nth_le h.2.2.2
  exact hw.trans (by
    have hh : ∀ i : V, repeatVec B i ≤ repeatVec B (i+1) := by
      intro i
      rw [repeatVec_succ, adjoin_def]
      exact le_trans (le_pair_right _ _) le_self_add
    let P (k : V) := ∀ i ≤ k, repeatVec B i ≤ repeatVec B k
    have step : ∀ k, P k → P (k+1) := by
      intro k hk i hi
      rcases lt_or_eq_of_le hi with h | rfl
      · exact (hk i (lt_succ_iff_le.mp h)).trans (hh k)
      · exact le_rfl
    have base : P 0 := by
      intro i hi
      rw [le_antisymm hi (zero_le i)]
    have arith : Language.DefinablePred ℒₒᵣ P := by
      unfold P
      arith_def
    have hall : ∀ n, P n := paInd arith base step
    exact hall r (len w) hle)

private theorem scope_positive {r B p w : V} (h : Eligible r B p w) :
    ∀ x t, scopeBound r B ≤ x → Code.replace x t (foundationEnvFormula w p) = foundationEnvFormula w p :=
  scope_of_eligible h h.2.1.isUFormula ((le_trans le_add_self h.1).trans le_self_add)

private theorem scope_negative {r B p w : V} (h : Eligible r B p w) (hn : Bootstrapping.neg ℒₒᵣ p ≤ B) :
    ∀ x t, scopeBound r B ≤ x →
      Code.replace x t (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p)) =
        foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p) :=
  scope_of_eligible h h.2.1.neg.isUFormula (hn.trans le_add_self)

private theorem exactRow_sent (r B p w : V) (hn : Bootstrapping.neg ℒₒᵣ p ≤ B) :
    Code.Sent (exactRow r B p w) := by
  classical
  unfold exactRow
  split
  · rename_i h
    apply oldBoundClosure_sent
    intro x t hx
    rw [foundationNNFOpen, sub_iff, Code.sub_neg, scope_positive h x t hx, scope_negative h hn x t hx]
  · exact sentZeroEq

private def NNFAt (T : V → Prop) (p w e : V) : Prop :=
  Dx (Dof T) (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p)) e ↔
    ¬Dx (Dof T) (foundationEnvFormula w p) e

private theorem exactRow_truth {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (r B p w : V) (hn : Bootstrapping.neg ℒₒᵣ p ≤ B) :
    T (exactRow r B p w) ↔ (Eligible r B p w → ∀ e, NNFAt T p w e) := by
  classical
  by_cases h : Eligible r B p w
  · rw [exactRow, if_pos h, foundationNNFUniversal_truth_allEnv cl ind _ _ _
      (scope_positive h) (scope_negative h hn), imp_iff_right h]; rfl
  · rw [exactRow, if_neg h, iff_true_intro cl.toAtomBool.atomTrue, true_iff]
    exact fun nope => (h nope).elim

private theorem eligible_child {r B p q w : V} (h : Eligible r B p w) (hle : q ≤ p)
    (hq : IsSemiformula ℒₒᵣ (len w) q) : Eligible r B q w :=
  ⟨(add_le_add_left hle _).trans h.1, hq, h.2.2⟩

private theorem eligible_binder {r B p q w : V} (h : Eligible r B p w) (hlt : q < p)
    (hq : IsSemiformula ℒₒᵣ (len w+1) q)
    (hB : Code.variableTerm (foundationEnvBinder q) ≤ B) :
    Eligible r B q (Code.variableTerm (foundationEnvBinder q) ∷ w) := by
  refine ⟨?_, by simpa using hq, finalNamedSlots_push h.2.2.1 (foundationEnvBinder_mod q), ?_⟩
  · rw [len_adjoin, add_right_comm]
    simpa [add_assoc] using (add_le_add_left (lt_iff_succ_le.mp hlt) (len w)).trans h.1
  · intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simpa using hB
    · simpa using h.2.2.2 j (by simpa using hi)

private theorem allRows_truth {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (r B p : V) (hn : Bootstrapping.neg ℒₒᵣ p ≤ B) :
    T (definableBoxFamily (exactRow r B) (repeatVec B r+1) p) ↔
      ∀ w, Eligible r B p w → ∀ e, NNFAt T p w e := by
  have od := exactDisjunctionH cl (propRefH_of_induction cl ind).sndH
  rw [definableBoxFamily_truth cl od _ _ _ (fun i _ => exactRow_sent r B p i hn)]
  constructor
  · intro h w hw
    exact (exactRow_truth cl ind r B p w hn).mp
      (h w (lt_succ_iff_le.mpr (eligible_cap hw))) hw
  · intro h w _
    exact (exactRow_truth cl ind r B p w hn).mpr (h w)

private theorem demorgan_and (A B : Prop) : (¬ A ∨ ¬ B) ↔ ¬ (A ∧ B) := by tauto
private theorem demorgan_or (A B : Prop) : (¬ A ∧ ¬ B) ↔ ¬ (A ∨ B) := by tauto

private theorem eligible_NNF_step {T : V → Prop} (cs : CSClauses (Dof T))
    {r B p : V} (ht : ∀ q < p, Code.variableTerm (foundationEnvBinder q) ≤ B)
    (ih : ∀ q < p, ∀ w, Eligible r B q w → ∀ e, NNFAt T q w e) :
    ∀ w, Eligible r B p w → ∀ e, NNFAt T p w e := by
  intro w h e
  unfold NNFAt
  rcases (IsSemiformula.case_iff (L := ℒₒᵣ)).mp h.2.1 with
    (⟨k,R,a,hR,ha,rfl⟩ | ⟨k,R,a,hR,ha,rfl⟩ | rfl | rfl |
     ⟨a,b,ha,hb,rfl⟩ | ⟨a,b,ha,hb,rfl⟩ | ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
  · rw [neg_rel (L := ℒₒᵣ) hR ha.isUTerm, foundationEnvFormula_nrel _ hR ha.isUTerm,
      foundationEnvFormula_rel _ hR ha.isUTerm, Dx_neg cs]
  · rw [neg_nrel (L := ℒₒᵣ) hR ha.isUTerm, foundationEnvFormula_nrel _ hR ha.isUTerm,
      foundationEnvFormula_rel _ hR ha.isUTerm, Dx_neg cs, not_not]
  · rw [neg_verum (L := ℒₒᵣ), foundationEnvFormula_verum, foundationEnvFormula_falsum, Dx_neg cs]
  · rw [neg_falsum (L := ℒₒᵣ), foundationEnvFormula_verum, foundationEnvFormula_falsum, Dx_neg cs, not_not]
  · have xa : a < (a ^⋏ b) := by simp
    have xb : b < (a ^⋏ b) := by simp
    have ar := ih a xa w (eligible_child h xa.le ha) e
    have br := ih b xb w (eligible_child h xb.le hb) e
    unfold NNFAt at ar br
    rw [neg_and (L := ℒₒᵣ) ha.isUFormula hb.isUFormula, foundationEnvFormula_and _ ha.isUFormula hb.isUFormula,
      foundationEnvFormula_or _ ha.neg.isUFormula hb.neg.isUFormula, Dx_or cs, Dx_and cs, ar, br]
    exact demorgan_and _ _
  · have xa : a < (a ^⋎ b) := by simp
    have xb : b < (a ^⋎ b) := by simp
    have ar := ih a xa w (eligible_child h xa.le ha) e
    have br := ih b xb w (eligible_child h xb.le hb) e
    unfold NNFAt at ar br
    rw [neg_or (L := ℒₒᵣ) ha.isUFormula hb.isUFormula, foundationEnvFormula_or _ ha.isUFormula hb.isUFormula,
      foundationEnvFormula_and _ ha.neg.isUFormula hb.neg.isUFormula, Dx_and cs, Dx_or cs, ar, br]
    exact demorgan_or _ _
  · exact foundationNNF_all_step cs ha h.2.2.1
      (ih a (by simp) _ (eligible_binder h (by simp) ha (ht a (by simp))))
  · exact foundationNNF_ex_step cs ha h.2.2.1
      (ih a (by simp) _ (eligible_binder h (by simp) ha (ht a (by simp))))

/-- Old CT₀ truth respects Foundation's internally coded logical negation,
including arbitrary nonstandard quantifier depth. The chart is bounded by
the root code and the old environment, not by any standard number. -/
theorem foundationNNF_semantic_env {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p w : V} (hp : IsSemiformula ℒₒᵣ (len w) p) (hw : FinalNamedSlots w) (e : V) :
    Dx (Dof T) (foundationEnvFormula w (Bootstrapping.neg ℒₒᵣ p)) e ↔
      ¬Dx (Dof T) (foundationEnvFormula w p) e := by
  let f (i : V) := Bootstrapping.neg ℒₒᵣ i + Code.variableTerm (foundationEnvBinder i)
  haveI : Language.DefinableFunction₁ ℒₒᵣ f := by
    unfold f Code.variableTerm foundationEnvBinder
    arith_def
  obtain ⟨s, _, hs⟩ := definable_rows f (p+1)
  let B := s+w
  let r := len w+p
  have bn (j : V) (hj : j < p+1) : Bootstrapping.neg ℒₒᵣ j ≤ B := by
    exact le_self_add.trans (((hs j hj).symm ▸ nth_le s j).trans le_self_add)
  have bt (j : V) (hj : j < p+1) : Code.variableTerm (foundationEnvBinder j) ≤ B := by
    exact le_add_self.trans (((hs j hj).symm ▸ nth_le s j).trans le_self_add)
  let R := definableBoxFamily (exactRow r B) (repeatVec B r + 1)
  haveI : Language.DefinableFunction₁ ℒₒᵣ R := by unfold R; arith_def
  have ht : ∀ i < p+1, T (R i) := by
    apply definable_truth_trace ind R
    intro i hi ih
    apply (allRows_truth cl ind r B i (bn i hi)).mpr
    apply eligible_NNF_step (Dof_clauses ((wclauses_num_iff T).mpr cl))
    · exact fun j hj => bt j (hj.trans hi)
    · intro j hj
      exact (allRows_truth cl ind r B j (bn j (hj.trans hi))).mp (ih j hj)
  exact (allRows_truth cl ind r B p (bn p (by simp))).mp (ht p (by simp)) w
    ⟨le_rfl, hp, hw, fun i _ => (nth_le w i).trans le_add_self⟩ e

theorem foundationNNF_semantic {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p : V} (hp : IsSemiformula ℒₒᵣ 0 p) (e : V) :
    Dx (Dof T) (foundationEnvFormula 0 (Bootstrapping.neg ℒₒᵣ p)) e ↔
      ¬Dx (Dof T) (foundationEnvFormula 0 p) e :=
  foundationNNF_semantic_env cl ind (by simpa using hp) (by intro i hi; simp at hi) e

/-- Semantic implication for Foundation's actual internal implication
code (whose antecedent is NNF-negated by the source syntax). -/
private theorem demorgan_imp (A B : Prop) : (¬ A ∨ B) ↔ (A → B) := by tauto

theorem foundationImp_semantic_env {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p q w : V} (hp : IsSemiformula ℒₒᵣ (len w) p) (hq : IsSemiformula ℒₒᵣ (len w) q)
    (hw : FinalNamedSlots w) (e : V) :
    Dx (Dof T) (foundationEnvFormula w (Bootstrapping.imp ℒₒᵣ p q)) e ↔
      (Dx (Dof T) (foundationEnvFormula w p) e →
        Dx (Dof T) (foundationEnvFormula w q) e) := by
  have cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  rw [Bootstrapping.imp, foundationEnvFormula_or _ hp.neg.isUFormula hq.isUFormula,
    Dx_or cs, foundationNNF_semantic_env cl ind hp hw]
  exact demorgan_imp _ _

theorem foundationImp_semantic {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p q : V} (hp : IsSemiformula ℒₒᵣ 0 p) (hq : IsSemiformula ℒₒᵣ 0 q) (e : V) :
    Dx (Dof T) (foundationEnvFormula 0 (Bootstrapping.imp ℒₒᵣ p q)) e ↔
      (Dx (Dof T) (foundationEnvFormula 0 p) e →
        Dx (Dof T) (foundationEnvFormula 0 q) e) :=
  foundationImp_semantic_env cl ind (by simpa using hp) (by simpa using hq)
    (by intro i hi; simp at hi) e

end PropSnd.Reflection
