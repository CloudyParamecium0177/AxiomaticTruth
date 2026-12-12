import PropSnd.Witness.EraseVacuousObject

/-! Paper II, final paragraph of Appendix A. The concrete countermodel has arithmetic
reduct ℕ. Its vacuous primitive universal quantifiers are assigned truth unconditionally. -/
namespace PropSnd.Witness.EraseVacuous.Countermodel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness Code
open PropSnd.Hilbert.Standard PropSnd.Hilbert.Standard3
open private lt_negF lt_andL lt_andR lt_allQF from PropSnd.Witness.Normalize

open Classical in
/-- Replace each vacuous universal by 0=0 and commute with the other constructors. -/
noncomputable def mu (f : ℕ) : ℕ :=
  let d := f / 4
  if f % 4 = 0 then f
  else if f % 4 = 1 then
    if _h : d < f then Code.neg (mu d) else 0
  else if f % 4 = 2 then
    if _h : π₁ d < f ∧ π₂ d < f then Code.and (mu (π₁ d)) (mu (π₂ d)) else 0
  else if _h : π₂ d < f then
    if FreeIn (π₁ d) (π₂ d) then Code.allQ (π₁ d) (mu (π₂ d)) else zeroEq
  else 0
termination_by f
decreasing_by all_goals first | assumption | exact _h.1 | exact _h.2

@[simp] private theorem mu_eqn (t u : ℕ) : mu (eqn t u) = eqn t u := by
  rw [mu]; simp [eqn]

@[simp] private theorem mu_neg (p : ℕ) : mu (Code.neg p) = Code.neg (mu p) := by
  have d : (Code.neg p) / 4 = p := by unfold Code.neg; omega
  have m : (Code.neg p) % 4 = 1 := by simp [Code.neg]
  rw [mu]; simp [d, m, lt_negF p]

@[simp] private theorem mu_and (p q : ℕ) : mu (Code.and p q) = Code.and (mu p) (mu q) := by
  have d : (Code.and p q) / 4 = ⟪p, q⟫ := by unfold Code.and; omega
  have m : (Code.and p q) % 4 = 2 := by simp [Code.and]
  rw [mu]; simp [d, m, lt_andL p q, lt_andR p q]

open Classical in
private theorem mu_allQ (v p : ℕ) : mu (allQ v p) =
    if FreeIn v p then allQ v (mu p) else zeroEq := by
  have d : (allQ v p) / 4 = ⟪v,p⟫ := by unfold allQ; omega
  have m : (allQ v p) % 4 = 3 := by simp [allQ]
  rw [mu]; simp [d, m, lt_allQF v p]

private theorem freeIn_mu (x : ℕ) : ∀ p : ℕ, FreeIn x (mu p) → FreeIn x p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases formulaCases p with ⟨a,b,rfl⟩ | ⟨q,rfl⟩ | ⟨q,r,rfl⟩ | ⟨v,q,rfl⟩
    · simp
    · simpa only [mu_neg, freeIn_neg_iff] using ih q (lt_negF q)
    · simp only [mu_and, freeIn_and_iff]
      exact Or.imp (ih q (lt_andL q r)) (ih r (lt_andR q r))
    · rw [mu_allQ]
      by_cases h : FreeIn v q
      · simp only [if_pos h, freeIn_allQ_iff]
        exact fun ⟨ne,ht⟩ => ⟨ne, ih q (lt_allQF v q) ht⟩
      · simp only [if_neg h]
        exact fun hx => ((sent_iff_not_freeIn _).mp sentZeroEq x hx).elim

private theorem sent_mu {p : ℕ} (hp : Sent p) : Sent (mu p) :=
  (sent_iff_not_freeIn _).mpr fun x h => (sent_iff_not_freeIn _).mp hp x (freeIn_mu x p h)

private theorem mu_replace (x : ℕ) {t : ℕ} (ht : Code.ClosedTerm t) :
    ∀ p : ℕ, mu (replace x t p) = replace x t (mu p) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases formulaCases p with ⟨a,b,rfl⟩ | ⟨q,rfl⟩ | ⟨q,r,rfl⟩ | ⟨v,q,rfl⟩
    · simp
    · simp [ih q (lt_negF q)]
    · simp [ih q (lt_andL q r), ih r (lt_andR q r)]
    · by_cases hv : v = x
      · subst v
        rw [sub_allQ, if_pos rfl, mu_allQ]
        by_cases h : FreeIn x q <;> simp [h, sentZeroEq x t]
      · have keep := freeIn_replace_iff (Ne.symm hv) ht q
        rw [sub_allQ, if_neg hv, mu_allQ, mu_allQ]
        by_cases h : FreeIn v q
        · rw [if_pos (keep.mpr h), if_pos h, sub_allQ, if_neg hv, ih q (lt_allQF v q)]
        · rw [if_neg (mt keep.mp h), if_neg h, sentZeroEq x t]

private theorem mu_simul (xs ts p n : ℕ) (hc : ClosedUpTo n ts) :
    mu (simulUpTo n xs ts p) = simulUpTo n xs ts (mu p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [simulUpTo_succ, simulUpTo_succ, mu_replace _ (hc n (by omega)), ih (fun i h => hc i (by omega))]

/-- The external predicate of the standard countermodel. -/
noncomputable def badTruth (e : ℕ) : Prop := Sent e ∧ StdT (mu e)

private theorem badTerm : TermClausesNV badTruth where
  atom a b ha hb := by
    have hs : Sent (eqn a b) := fun x r => by rw [sub_eqn, ha x r, hb x r]
    simp [badTruth, hs, stdT_clauses.atom a b ha hb]
  neg p hp := by
    simp [badTruth, sentNeg p hp, hp, stdT_clauses.neg _ (sent_mu hp)]
  and p q hp hq := by
    simp [badTruth, sentAnd p q hp hq, hp, hq, stdT_clauses.and _ _ (sent_mu hp) (sent_mu hq)]
  allQ v p hs hv := by
    have hs' := sent_mu hs
    rw [mu_allQ, if_pos hv] at hs'
    simp only [badTruth, hs, true_and, mu_allQ, if_pos hv, stdT_termClauses.allQ _ _ hs']
    exact forall_congr' fun t => imp_congr_right fun ht => by
      simp only [show Sent (replace v t p) from Subst.sentInstanceTerm hs ht, true_and, mu_replace _ ht]

private theorem badNum : NVClauses badTruth := by
  refine ⟨badTerm.toAtomBool, fun v p hs hv => ?_⟩
  rw [badTerm.allQ v p hs hv]
  refine ⟨fun h a => h _ (num_closed a), fun h t ht => ?_⟩
  have hm := sent_mu hs
  rw [mu_allQ, if_pos hv] at hm
  have good := (h (value t)).2
  refine ⟨Subst.sentInstanceTerm hs ht, ?_⟩
  rw [mu_replace _ ht, stdT_replace_closed hm ht, ← mu_replace _ (num_closed _)]
  exact good

private theorem badReg : Reg badTruth := by
  intro p xs ts us hd hl hl' h hs hs'
  have ct : ClosedUpTo (len xs) ts := fun i hi => (h i hi).1
  have cu : ClosedUpTo (len xs) us := fun i hi => (h i hi).2.1
  have et := mu_simul xs ts p (len xs) ct
  have eu := mu_simul xs us p (len xs) cu
  change mu (simul xs ts p) = simul xs ts (mu p) at et
  change mu (simul xs us p) = simul xs us (mu p) at eu
  simpa only [badTruth, hs, hs', true_and, et, eu] using
    stdT_reg (mu p) xs ts us hd hl hl' h (et ▸ sent_mu hs) (eu ▸ sent_mu hs')

private theorem rejects : ¬ badTruth (exQ 0 (zeroEq : ℕ)) := by
  have hn := (sent_iff_not_freeIn _).mp (sentNeg _ (sentZeroEq (V := ℕ))) 0
  intro h
  have h' := h.2
  rw [Code.exQ, mu_neg, mu_allQ, if_neg hn] at h'
  exact (stdT_clauses.neg _ sentZeroEq).mp h' stdT_clauses.atomTrue

/-- The rejected internal code is literally the quotation of this PA theorem. -/
theorem rejects_PA_theorem :
    ∃ φ : Sentence ℒₒᵣ, 𝗣𝗔 ⊢ φ ∧ ¬ badTruth (qf 0 ![] φ) := by
  let φ : Sentence ℒₒᵣ := “∃ x, 0 = 0”
  refine ⟨φ, ?_, ?_⟩
  · haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
    apply provable_of_models.{0}
    intro M _ _
    simp [φ, models_iff]
  · exact rejects

/-- Full induction with parameters for the expanded language of the concrete model. -/
theorem fullInduction {n : ℕ} (φ : Semisentence PropSnd.Arithmetic.Object.L (n+1))
    (e : Fin n → ℕ) :
    let P := fun a : ℕ => Semiformula.Eval (PropSnd.Arithmetic.Object.expanded badTruth)
      (a :> e) Empty.elim φ
    P 0 → (∀ a, P a → P (a+1)) → ∀ a, P a := by
  intro P h0 hs a
  exact Nat.rec h0 hs a

/-- A single predicate on ℕ satisfies both nonvacuous presentations, regularity, typing,
soundness and bounded induction, and rejects the existential closure of 0=0. -/
theorem counterexample :
    ∃ T : ℕ → Prop, NVClauses T ∧ TermClausesNV T ∧ Reg T ∧ Typing T ∧ SndH T ∧
      IDelta0 T ∧ ¬ T (exQ 0 zeroEq) := by
  refine ⟨badTruth, badNum, badTerm, badReg, fun _ h => h.1, ?_, ?_, rejects⟩
  · apply PropRefH.sndH
    apply Object.propRefH_of_induction_boolean ⟨badNum.neg, badNum.and⟩
    intro c d m B h0 hs k
    induction k with
    | zero => exact h0
    | succ n ih => exact hs n ih
  · intro k p e h0 hs n
    induction n with
    | zero => exact h0
    | succ n ih => exact hs n ih

end PropSnd.Witness.EraseVacuous.Countermodel
