
import PropSnd.NumeralRule.PositiveHistoryQueryBound
import PropSnd.NumeralRule.PositiveHistoryLocalInduction
import PropSnd.NumeralRule.WitnessRoster
import Mathlib.Tactic.FinCases
set_option maxRecDepth 2048
set_option maxHeartbeats 100000
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessTable
open scoped LO.FirstOrder.Arithmetic
open Code
open private eval_lift eval_tr from PropSnd.Arithmetic.Theory
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def eligibleBase : Semisentence ℒₒᵣ 1 :=
  “p. !sentenceDef p ∧ !(exTagP .arg).graph 1 p”

def growthEligible : Semisentence L 1 :=
  “p. !(lift eligibleBase) p ∧ !tr p”

def rowInstanceP : Program :=
  .replace (.call (exNameP .arg) (.fst .arg)) (.num (.snd .arg)) (.call (exMatrixP .arg) (.fst .arg))

def growthInstanceGraph : Semisentence ℒₒᵣ 3 :=
  “p a q. ∃ r, !pairDef r p a ∧ !rowInstanceP.graph q r”

def growthWitness : Semisentence L 2 :=
  “p a. ∃ q, !(lift growthInstanceGraph) p a q ∧ !tr q”

theorem eligibleBase_read (p : V) :
    Semiformula.Evalbm V ![p] eligibleBase ↔ Sent p ∧ (exTagP .arg).eval p = 1 := by
  simp [eligibleBase,(Program.impl (V:=V) (exTagP .arg)).spec.iff,eq_comm]

theorem growthEligible_read (P : V → Prop) (p : V) :
    Semiformula.Eval (expanded P) ![p] Empty.elim growthEligible ↔
      (Sent p ∧ (exTagP .arg).eval p = 1) ∧ P p := by
  simp [growthEligible,eval_lift,eval_tr,eligibleBase_read]

theorem rowInstanceP_eval (p a : V) :
    rowInstanceP.eval ⟪p,a⟫ = rowInstance p a := by
  simp [rowInstanceP,rowInstance]

theorem growthInstanceGraph_read (p a q : V) :
    Semiformula.Evalbm V ![p,a,q] growthInstanceGraph ↔ q = rowInstance p a := by
  simp [growthInstanceGraph,(Program.impl (V:=V) rowInstanceP).spec.iff,rowInstanceP_eval]

theorem growthWitness_read (P : V → Prop) (p a : V) :
    Semiformula.Eval (expanded P) ![p,a] Empty.elim growthWitness ↔ P (rowInstance p a) := by
  have hv (q : V) : (fun i : Fin 3 =>
     Semiterm.val (expanded P) ![q,p,a] Empty.elim (![#1,#2,#0] i)) = ![p,a,q] := by
    funext i; fin_cases i <;> rfl
  simp [growthWitness,eval_lift,eval_tr,hv,growthInstanceGraph_read]

private theorem only_of_ex_sentence {p q x : V} (he : p = exQ x q) (hs : Sent p) :
    Only x q := by
  have hx : Sent (exQ x q) := by rw [← he]; exact hs
  exact (fun y r hn => by
    have H : Sent (allQ x (Code.neg q)) := (sent_neg_iff _).mp hx
    have hh := H y r
    rw [sub_allQ,if_neg (Ne.symm hn),Code.sub_neg] at hh
    exact neg_inj (PropSnd.Hilbert.allQ_inj hh).2)

theorem growthEligible_witness {U : V → Prop} (cl : Clauses U) {p : V}
    (h : Semiformula.Eval (expanded U) ![p] Empty.elim growthEligible) :
    ∃ a, U (rowInstance p a) := by
  obtain ⟨⟨hs,ht⟩,hU⟩ := (growthEligible_read U p).mp h
  have he := exTagP_sound ht
  obtain ⟨_,⟨v,rfl⟩,hv⟩ :=
    (((wclauses_num_iff U).mpr cl).truth_exQ witnessClass_num (he ▸ hs)).mp (he ▸ hU)
  exact ⟨v,hv⟩

set_option allowUnsafeReducibility true
attribute [local irreducible] Program.eval historyQueryBound growthEligible growthWitness

private theorem growthEligible_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s p : V) (hps : p ≤ s) :
    Semiformula.Eval (expanded (localTruthAt U (historyQueryBound base valid ext s))) ![p] Empty.elim growthEligible ↔
      Semiformula.Eval (expanded U) ![p] Empty.elim growthEligible := by
  rw [growthEligible_read,growthEligible_read]
  apply and_congr_right
  intro h
  unfold localTruthAt
  exact historyQuery_agreement_raw cl θ base valid ext s p hps h.1

private theorem growthWitness_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s p a : V) (hps : p ≤ s) (hs : Sent p) (ht : (exTagP .arg).eval p = 1) :
    Semiformula.Eval (expanded (localTruthAt U (historyQueryBound base valid ext s))) ![p,a] Empty.elim growthWitness ↔
      Semiformula.Eval (expanded U) ![p,a] Empty.elim growthWitness := by
  rw [growthWitness_read,growthWitness_read]
  let x := (exNameP .arg).eval p
  let f := (exMatrixP .arg).eval p
  have he : p = exQ x f := exTagP_sound ht
  have hb : exQ x f ≤ s := he ▸ hps
  change U (localSatInstanceP.eval ⟪historyQueryBound base valid ext s,replace x (num a) f⟫) ↔ U (replace x (num a) f)
  exact historyQuery_agreement_growth cl θ base valid ext s x f a hb (only_of_ex_sentence he hs)

/-- A common bound, using every eligible closed existential through b.
The extra n argument is the running prefix during collection. -/
def growthCommonPrefix : Semisentence L 3 :=
  “n b t. ∀ p, p < n → ¬ (b < p) → !growthEligible p →
      ∃ a, ¬ (t < a) ∧ !growthWitness p a”

def growthCommon : Semisentence L 2 :=
  “b t. ∀ p, ¬ (b < p) → !growthEligible p → ∃ a, ¬ (t < a) ∧ !growthWitness p a”

def growthCollect : Semisentence L 2 :=
  “n b. ∃ t, !growthCommonPrefix n b t”

def growthLeast : Semisentence L 2 :=
  “b t. !growthCommon b t ∧ (∀ u, u < t → ¬ !growthCommon b u)”

theorem growthCommonPrefix_read (P : V → Prop) (n b t : V) :
    Semiformula.Eval (expanded P) ![n,b,t] Empty.elim growthCommonPrefix ↔
    ∀ p, p < n → p ≤ b → Semiformula.Eval (expanded P) ![p] Empty.elim growthEligible →
      ∃ a ≤ t, Semiformula.Eval (expanded P) ![p,a] Empty.elim growthWitness := by
  have hv (p a : V) : (fun i : Fin 2 =>
     Semiterm.val (expanded P) ![a,p,n,b,t] Empty.elim (![#1,#0] i)) = ![p,a] := by
    funext i; fin_cases i <;> rfl
  have he (p : V) : (fun _ : Fin 1 => p) = ![p] := by funext i; fin_cases i; rfl
  simp [growthCommonPrefix,he,hv]

theorem growthCommon_read (P : V → Prop) (b t : V) :
    Semiformula.Eval (expanded P) ![b,t] Empty.elim growthCommon ↔
    ∀ p ≤ b, Semiformula.Eval (expanded P) ![p] Empty.elim growthEligible →
      ∃ a ≤ t, Semiformula.Eval (expanded P) ![p,a] Empty.elim growthWitness := by
  have hv (p a : V) : (fun i : Fin 2 =>
     Semiterm.val (expanded P) ![a,p,b,t] Empty.elim (![#1,#0] i)) = ![p,a] := by
    funext i; fin_cases i <;> rfl
  have he (p : V) : (fun _ : Fin 1 => p) = ![p] := by funext i; fin_cases i; rfl
  simp [growthCommon,he,hv]

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem growthCollect_read (P : V → Prop) (n b : V) :
    Semiformula.Eval (expanded P) ![n,b] Empty.elim growthCollect ↔
    ∃ t, Semiformula.Eval (expanded P) ![n,b,t] Empty.elim growthCommonPrefix := by
  have h (t : V) : (fun i : Fin 3 =>
    Semiterm.val (expanded P) ![t,n,b] Empty.elim (![#1,#2,#0] i)) = ![n,b,t] := by
    funext i; fin_cases i <;> rfl
  simp [growthCollect,h]

theorem growthCommon_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s b t : V) (hbs : b ≤ s) :
    Semiformula.Eval (expanded (localTruthAt U (historyQueryBound base valid ext s))) ![b,t] Empty.elim growthCommon ↔
      Semiformula.Eval (expanded U) ![b,t] Empty.elim growthCommon := by
  rw [growthCommon_read,growthCommon_read]
  let P := localTruthAt U (historyQueryBound base valid ext s)
  constructor
  · intro H p hp hU
    have he := growthEligible_agreement cl θ base valid ext s p (hp.trans hbs)
    obtain ⟨a,ha,hw⟩ := H p hp (he.mpr hU)
    have hh := (growthEligible_read U p).mp hU
    exact ⟨a,ha,(growthWitness_agreement cl θ base valid ext s p a (hp.trans hbs) hh.1.1 hh.1.2).mp hw⟩
  · intro H p hp hP
    have he := growthEligible_agreement cl θ base valid ext s p (hp.trans hbs)
    have hU := he.mp hP
    obtain ⟨a,ha,hw⟩ := H p hp hU
    have hh := (growthEligible_read U p).mp hU
    exact ⟨a,ha,(growthWitness_agreement cl θ base valid ext s p a (hp.trans hbs) hh.1.1 hh.1.2).mpr hw⟩

/-- Local first-order induction performs bounded collection of actual
numeral witnesses. This avoids using tuple proof assembly to obtain
the separate source-dependent growth bound. -/
theorem growthCommon_exists {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s b : V) (hbs : b ≤ s) :
    ∃ t, Semiformula.Eval (expanded U) ![b,t] Empty.elim growthCommon := by
  let d := historyQueryBound base valid ext s
  let P := localTruthAt U d
  have H := localTruthAt_fullInduction cl θ d growthCollect ![b]
    ((growthCollect_read P 0 b).mpr ⟨0,(growthCommonPrefix_read P 0 b 0).mpr
      (fun p hp => False.elim ((not_lt_of_ge (zero_le p)) hp))⟩)
    (fun n ih => (growthCollect_read P (n+1) b).mpr (by
      obtain ⟨t,ht⟩ := (growthCollect_read P n b).mp ih
      have prev := (growthCommonPrefix_read P n b t).mp ht
      by_cases hh : n ≤ b ∧ Semiformula.Eval (expanded P) ![n] Empty.elim growthEligible
      · have hns : n ≤ s := hh.1.trans hbs
        have eU := (growthEligible_agreement cl θ base valid ext s n hns).mp hh.2
        obtain ⟨a,ha⟩ := growthEligible_witness cl eU
        have hP := (growthEligible_read U n).mp eU
        have aw := (growthWitness_agreement cl θ base valid ext s n a hns hP.1.1 hP.1.2).mpr
          ((growthWitness_read U n a).mpr ha)
        apply Exists.intro (max t a)
        apply (growthCommonPrefix_read P (n+1) b (max t a)).mpr
        intro p hp jp ep
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hp) with hp' | rfl
        · obtain ⟨v,hv,he⟩ := prev p hp' jp ep
          exact ⟨v,hv.trans (le_max_left _ _),he⟩
        · exact ⟨a,le_max_right _ _,aw⟩
      · refine ⟨t,(growthCommonPrefix_read P (n+1) b t).mpr ?_⟩
        intro p hp jp ep
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hp) with hp' | rfl
        · exact prev p hp' jp ep
        · exact False.elim (hh ⟨jp,ep⟩)))
  obtain ⟨t,ht⟩ := (growthCollect_read P (b+1) b).mp (H (b+1))
  refine ⟨t,(growthCommon_agreement cl θ base valid ext s b t hbs).mp ?_⟩
  apply (growthCommon_read P b t).mpr
  intro p hp
  exact (growthCommonPrefix_read P (b+1) b t).mp ht p (lt_succ_iff_le.mpr hp) hp

omit [V ⊧ₘ* 𝗣𝗔] in
theorem growthLeast_read (P : V → Prop) (b t : V) :
    Semiformula.Eval (expanded P) ![b,t] Empty.elim growthLeast ↔
    Semiformula.Eval (expanded P) ![b,t] Empty.elim growthCommon ∧
      ∀ u < t, ¬Semiformula.Eval (expanded P) ![b,u] Empty.elim growthCommon := by
  have h1 : (fun i : Fin 2 =>
      Semiterm.val (expanded P) ![b,t] Empty.elim (![#0,#1] i)) = ![b,t] := by
    funext i; fin_cases i <;> rfl
  have h2 (u : V) : (fun i : Fin 2 =>
      Semiterm.val (expanded P) ![u,b,t] Empty.elim (![#1,#0] i)) = ![b,u] := by
    funext i; fin_cases i <;> rfl
  simp [growthLeast,h1,h2]

def growthLeastPrefix : Semisentence L 2 :=
  “n b. (∃ t, t < n ∧ !growthCommon b t) → ∃ t, t < n ∧ !growthLeast b t”

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem growthLeastPrefix_read (P : V → Prop) (n b : V) :
    Semiformula.Eval (expanded P) ![n,b] Empty.elim growthLeastPrefix ↔
    ((∃ t < n, Semiformula.Eval (expanded P) ![b,t] Empty.elim growthCommon) →
     ∃ t < n, Semiformula.Eval (expanded P) ![b,t] Empty.elim growthLeast) := by
  have h (t : V) : (fun i : Fin 2 =>
      Semiterm.val (expanded P) ![t,n,b] Empty.elim (![#2,#0] i)) = ![b,t] := by
    funext i; fin_cases i <;> rfl
  simp [growthLeastPrefix,h]

theorem growthLeast_agreement {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s b t : V) (hbs : b ≤ s) :
    Semiformula.Eval (expanded (localTruthAt U (historyQueryBound base valid ext s))) ![b,t] Empty.elim growthLeast ↔
      Semiformula.Eval (expanded U) ![b,t] Empty.elim growthLeast := by
  rw [growthLeast_read,growthLeast_read,growthCommon_agreement cl θ base valid ext s b t hbs]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro _
  exact (growthCommon_agreement cl θ base valid ext s b u hbs).not

/-- The paper's canonical g_U(b), using an alternate argument from
local collection and least number rather than the tuple proof. No
assumption on Ackermann or any particular arithmetic growth is used. -/
theorem growthLeast_exists {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3) (ext : Semisentence ℒₒᵣ 4)
    (s b : V) (hbs : b ≤ s) :
    ∃ t, Semiformula.Eval (expanded U) ![b,t] Empty.elim growthLeast := by
  let d := historyQueryBound base valid ext s
  let P := localTruthAt U d
  have H := localTruthAt_fullInduction cl θ d growthLeastPrefix ![b]
    ((growthLeastPrefix_read P 0 b).mpr (by simp))
    (fun n ih => (growthLeastPrefix_read P (n+1) b).mpr (by
      intro hn
      by_cases old : ∃ t<n, Semiformula.Eval (expanded P) ![b,t] Empty.elim growthCommon
      · obtain ⟨t,ht,hl⟩ := (growthLeastPrefix_read P n b).mp ih old
        exact ⟨t,ht.trans (lt_add_one _),hl⟩
      · obtain ⟨t,ht,hc⟩ := hn
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with hlt | he
        · exact False.elim (old ⟨t,hlt,hc⟩)
        · subst t
          exact ⟨n,lt_add_one _,(growthLeast_read P b n).mpr
            ⟨hc,fun u hu hg => old ⟨u,hu,hg⟩⟩⟩))
  obtain ⟨t,ht⟩ := growthCommon_exists cl θ base valid ext s b hbs
  have hp := (growthCommon_agreement cl θ base valid ext s b t hbs).mpr ht
  obtain ⟨u,_,hu⟩ := (growthLeastPrefix_read P (t+1) b).mp (H (t+1)) ⟨t,lt_add_one _,hp⟩
  exact ⟨u,(growthLeast_agreement cl θ base valid ext s b u hbs).mp hu⟩

theorem growthLeast_unique (P : V → Prop) {b t u : V}
    (ht : Semiformula.Eval (expanded P) ![b,t] Empty.elim growthLeast)
    (hu : Semiformula.Eval (expanded P) ![b,u] Empty.elim growthLeast) : t = u := by
  have ht' := (growthLeast_read P b t).mp ht
  have hu' := (growthLeast_read P b u).mp hu
  exact le_antisymm (le_of_not_gt (fun h => ht'.2 u h hu'.1)) (le_of_not_gt (fun h => hu'.2 t h ht'.1))

end PropSnd.NumeralRule.PositiveHistory
