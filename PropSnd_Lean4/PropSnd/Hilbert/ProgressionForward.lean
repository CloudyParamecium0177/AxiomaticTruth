import PropSnd.Hilbert.Reflection
import PropSnd.Hilbert.PolyTruth
import PropSnd.Hilbert.ClosedSubst

namespace PropSnd.Hilbert.Progression
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def foldP : Program :=
  .recN (.imp (.eqn .zero .zero) (.eqn .zero .zero))
    (.condEq Program.k .zero (.entry Program.par Program.k)
      (.conj Program.acc (.entry Program.par Program.k)))

/-- The left-associated prefix conjunction, including its empty case. -/
noncomputable def fold (s n : V) : V := foldP.eval ⟪n,s⟫

@[simp] theorem fold_zero (s : V) : fold s 0 = top := by simp [fold, foldP, top, zeroEq]

theorem fold_succ (s n : V) :
    fold s (n+1) = if n=0 then nth s n else Code.and (fold s n) (nth s n) := by
  unfold fold foldP
  rw [Program.eval_rec_succ]
  simp [Program.k, Program.par, Program.acc]

instance fold_def : Language.DefinableFunction₂ ℒₒᵣ (fold (V := V)) := by unfold fold; arith_def

theorem fold_sent {s : V} (hs : SentSeq s) (n : V) :
    n ≤ len s → Sent (fold s n) := by
  induction n using paInd
  · arith_def
  case z => intro _; simpa [top] using sentImp _ _ (sentZeroEq (V := V)) sentZeroEq
  case step n ih =>
    intro hn
    have h : n < len s := (lt_succ_iff_le.mpr le_rfl).trans_le hn
    rw [fold_succ]
    split
    · exact hs n h
    · exact sentAnd _ _ (ih h.le) (hs _ h)

theorem fold_proof {s : V} (hs : SentSeq s) (n : V) :
    n ≤ len s → HPr s (fold s n) := by
  induction n using paInd
  · arith_def
  case z => intro _; simpa [top] using HRules.identity (Γ := s) zeroEq sentZeroEq
  case step n ih =>
    intro hn
    have h : n < len s := (lt_succ_iff_le.mpr le_rfl).trans_le hn
    have hq := hs n h
    rw [fold_succ]
    split
    · exact HPr.premise h hq
    · exact HRules.conjoin _ _ (ih h.le) (HPr.premise h hq) (fold_sent hs _ h.le) hq

theorem fold_project {s Γ : V} (hs : SentSeq s) (n : V) :
    n ≤ len s → HPr Γ (fold s n) → ∀ i < n, HPr Γ (nth s i) := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih =>
    intro hn hp i hi
    have h : n < len s := (lt_succ_iff_le.mpr le_rfl).trans_le hn
    rw [fold_succ] at hp
    by_cases hz : n = 0
    · have hi0 : i = 0 := by simpa [hz] using hi
      simpa [hz,hi0] using hp
    · rw [if_neg hz] at hp
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
      · exact ih h.le (HPr.mp (HRules.projLeft _ _ (fold_sent hs _ h.le) (hs _ h)) hp) _ hi
      · exact HPr.mp (HRules.projRight _ _ (fold_sent hs _ h.le) (hs _ h)) hp

theorem fold_truth {T : V → Prop} (pr : PropRefH T) {s : V} (hs : SentSeq s) :
    T (fold s (len s)) ↔ ∀ i < len s, T (nth s i) := by
  constructor
  · intro ht i hi
    let Γ := concat 0 (fold s (len s))
    have hΓ : len Γ = 1 := by simp [Γ]
    have he : nth Γ 0 = fold s (len s) := by simp [Γ]
    have hΓe (j : V) (hj : j < len Γ) : nth Γ j = fold s (len s) := by
      have : j = 0 := by simpa [hΓ] using hj
      simpa [this] using he
    have hf := fold_sent hs (len s) le_rfl
    have hp : HPr Γ (fold s (len s)) := by
      rw [← he]
      exact HPr.premise (by simp [hΓ]) (he.symm ▸ hf)
    exact pr Γ _ (fun j hj => (hΓe j hj).symm ▸ hf)
      (fun j hj => (hΓe j hj).symm ▸ ht) (sentEntry hs i)
      (fold_project hs _ le_rfl hp i hi)
  · intro hall
    exact pr s _ hs hall (fold_sent hs _ le_rfl) (fold_proof hs _ le_rfl)

/-- Literal arithmetic substitution for the single distinguished variable. -/
private def instListP : Program :=
  .replace .zero (.fst Program.par) (.entry (.snd Program.par) Program.k)

noncomputable def instList (s t : V) : V := Program.tab instListP (len s) ⟪t,s⟫

@[simp] theorem instList_len (s t : V) : len (instList s t) = len s := Program.len_tab ..

theorem instList_nth (s t i : V) (hi : i < len s) :
    nth (instList s t) i = replace 0 t (nth s i) := by
  unfold instList
  rw [Program.tab_entry _ _ _ _ hi]
  simp [instListP, Program.par, Program.k]

theorem fold_replace (s t n : V) : n ≤ len s →
    fold (instList s t) n = replace 0 t (fold s n) := by
  induction n using paInd
  · unfold instList; arith_def
  case z => simp [top, zeroEq]
  case step n ih =>
    intro hn
    have h : n < len s := (lt_succ_iff_le.mpr le_rfl).trans_le hn
    rw [fold_succ, fold_succ, instList_nth _ _ _ h, ih h.le]
    split <;> simp

/-- A term whose only possible free variable is the distinguished variable 0. -/
def OnlyZero (t : V) : Prop := ∀ v r, v ≠ 0 → replaceTerm v r t = t

open private four_inj lt_succT lt_addL lt_addR lt_mulL lt_mulR from PropSnd.Hilbert.ClosedSubst
private theorem avoids_term_general {t : V} (ht : ClosedTerm t) (f : V) : ∀ x v r : V,
    x = v ∨ replaceTerm x r f = f →
    replaceTerm x r (replaceTerm v t f) = replaceTerm v t f := by
  apply paStrong (P := fun f : V => ∀ x v r, x = v ∨ replaceTerm x r f = f →
    replaceTerm x r (replaceTerm v t f) = replaceTerm v t f)
  · arith_def
  intro f ih x v r h
  rcases termCases f with rfl | ⟨y, rfl⟩ | ⟨u, rfl⟩ | ⟨u, w, rfl⟩ | ⟨u, w, rfl⟩
  · simp
  · by_cases e : y = v
    · subst e; simp only [sub_variableTerm, if_true]; exact ht x r
    · rw [sub_variableTerm, if_neg e]
      rcases h with rfl | h
      · simp [e]
      · exact h
  · rw [sub_succ] at h
    simp only [succ, add_left_inj, four_inj] at h
    simp only [sub_succ, ih u (lt_succT u) x v r h]
  · rw [Code.sub_add] at h
    simp only [Code.add, add_left_inj, four_inj, pair_ext_iff] at h
    simp only [Code.sub_add, ih u (lt_addL u w) x v r (h.imp_right And.left),
      ih w (lt_addR u w) x v r (h.imp_right And.right)]
  · rw [Code.sub_mul] at h
    simp only [Code.mul, add_left_inj, four_inj, pair_ext_iff] at h
    simp only [Code.sub_mul, ih u (lt_mulL u w) x v r (h.imp_right And.left),
      ih w (lt_mulR u w) x v r (h.imp_right And.right)]

theorem replace_closed_of_onlyZero {u t : V} (hu : OnlyZero u) (ht : ClosedTerm t) :
    ClosedTerm (replaceTerm 0 t u) := by
  intro v r
  by_cases hv : v = 0
  · exact avoids_term_general ht u v 0 r (.inl hv)
  · exact avoids_term_general ht u v 0 r (.inr (hu v r hv))

/-- The legal rows under consideration. The four original terms are checked
independently, and each entry must literally be an implication of equations. -/
def Rows (s : V) : Prop :=
  ∀ i < len s, ∃ p q r u : V,
    OnlyZero p ∧ OnlyZero q ∧ OnlyZero r ∧ OnlyZero u ∧
    nth s i = imp (eqn p q) (eqn r u)

def GoodAt (T : V → Prop) (a : V) : Prop :=
  ∀ t s : V, ClosedTerm t → value t = a → Rows s →
    (T (replace 0 t (fold s (len s))) ↔ T (replace 0 (num a) (fold s (len s))))

def ProgressionRegularity (T : V → Prop) : Prop :=
  ∀ d > 0, ∃ h k : V, 0 < k ∧ ∀ i < d, GoodAt T (h+k*i)

theorem instList_sent {s t : V} (hs : Rows s) (ht : ClosedTerm t) :
    SentSeq (instList s t) := by
  intro i hi
  rw [instList_len] at hi
  obtain ⟨p,q,r,u,hp,hq,hr,hu,he⟩ := hs i hi
  rw [instList_nth _ _ _ hi, he, sub_imp, sub_eqn, sub_eqn]
  exact sentImp _ _ (Standard.sent_eqn (replace_closed_of_onlyZero hp ht) (replace_closed_of_onlyZero hq ht))
    (Standard.sent_eqn (replace_closed_of_onlyZero hr ht) (replace_closed_of_onlyZero hu ht))

theorem instList_truth_congr {T : V → Prop} (cl : AtomBool T) {s t t' : V}
    (hs : Rows s) (ht : ClosedTerm t) (ht' : ClosedTerm t') (hv : value t = value t')
    (i : V) (hi : i < len s) :
    T (nth (instList s t) i) ↔ T (nth (instList s t') i) := by
  obtain ⟨p,q,r,u,hp,hq,hr,hu,he⟩ := hs i hi
  let bc : BooleanClauses T := ⟨cl.neg, cl.and⟩
  have htImp {e : V} (he : ClosedTerm e) :
      T (replace 0 e (imp (eqn p q) (eqn r u))) ↔
      (value (replaceTerm 0 e p) = value (replaceTerm 0 e q) →
        value (replaceTerm 0 e r) = value (replaceTerm 0 e u)) := by
    have cp := replace_closed_of_onlyZero hp he
    have cq := replace_closed_of_onlyZero hq he
    have cr := replace_closed_of_onlyZero hr he
    have cu := replace_closed_of_onlyZero hu he
    rw [sub_imp, sub_eqn, sub_eqn,
      bc.impl (Standard.sent_eqn cp cq) (Standard.sent_eqn cr cu),
      cl.atom _ _ cp cq, cl.atom _ _ cr cu]
  rw [instList_nth _ _ _ hi, instList_nth _ _ _ hi, he, htImp ht, htImp ht']
  simp only [Subst.value_replaceTerm_congr (v := (0 : V)) hv]

theorem goodAt_of_propRef {T : V → Prop} (cl : AtomBool T) (pr : PropRefH T) (a : V) :
    GoodAt T a := by
  intro t s ht hv hs
  have ht' := num_closed a
  have hval : value t = value (num a) := by simpa [val_num] using hv
  rw [← fold_replace s t (len s) le_rfl, ← fold_replace s (num a) (len s) le_rfl,
    ← instList_len s t, fold_truth pr (instList_sent hs ht),
    instList_len, ← instList_len s (num a), fold_truth pr (instList_sent hs ht'), instList_len]
  exact forall_congr' fun i => forall_congr' fun hi => instList_truth_congr cl hs ht ht' hval i hi

/-- Forward implication of the progression criterion. Neither a quantifier
clause nor any syntactic regularity principle is needed in this direction. -/
theorem progressionRegularity_of_propRef {T : V → Prop} (cl : AtomBool T) (pr : PropRefH T) :
    ProgressionRegularity T :=
  fun _ _ => ⟨0, 1, by simp, fun _ _ => goodAt_of_propRef cl pr _⟩

end PropSnd.Hilbert.Progression
