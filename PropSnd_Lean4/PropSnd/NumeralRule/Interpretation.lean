import PropSnd.NumeralRule.Internal

/-! Interpretation of the *same* internally generated code, one successor at a
time. Only the deductions for fixed standard levels iterate truth clauses. -/

namespace PropSnd.NumeralRule.Internal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private bname_ne from PropSnd.Witness.Generator

private theorem map₂ {α β : Type*} (f : α → β) (x y : α) :
    (fun i => f (![x,y] i)) = ![f x,f y] := by
  funext i; match i with
  | ⟨0,_⟩ | ⟨1,_⟩ => rfl

private theorem map₃ {α β : Type*} (f : α → β) (x y z : α) :
    (fun i => f (![x,y,z] i)) = ![f x,f y,f z] := by
  funext i; match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl

private theorem replace_qf_zero (r : V) (a : Fin n → V) (φ : Semisentence ℒₒᵣ n) :
    replace 0 r (qf 3 a φ) = qf 3 (fun i => replaceTerm 0 r (a i)) φ :=
  replace_qf_slot bb (fun m => by simpa using bname_ne (V := V) 0 (by decide) m) r a φ

private theorem replace_qf_one (r : V) (a : Fin n → V) (φ : Semisentence ℒₒᵣ n) :
    replace 1 r (qf 3 a φ) = qf 3 (fun i => replaceTerm 1 r (a i)) φ := replace_qf_y r a φ

private noncomputable def query (t prev : V) : V :=
  allQ 0 (imp (qf 3 ![t, variableTerm 0] inRange) prev)

private noncomputable def body (base : Semisentence ℒₒᵣ 2) (k w t prev : V) : V :=
  Code.and (qf 3 ![num k, num w, t] (terminal base)) (query t prev)

private theorem closedCritical (base : Semisentence ℒₒᵣ 2) (k w prev : V) :
    replace 0 (num w) (critical base k prev) = exQ 1 (body base k w (variableTerm 1) prev) := by
  simp only [critical, exQ, Code.sub_neg, sub_allQ, Arithmetic.one_ne_zero, if_false, sub_and,
    if_true, replace_qf_zero, map₃, sub_num, sub_variableTerm, body, query]

private theorem body_instance (base : Semisentence ℒₒᵣ 2) (k w m prev : V) (h : Only 0 prev) :
    replace 1 (num m) (body base k w (variableTerm 1) prev) = body base k w (num m) prev := by
  simp only [body, query, sub_and, sub_allQ, zero_ne_one, if_false, sub_imp,
    replace_qf_one, map₂, map₃, sub_num, sub_variableTerm, if_true, h _ _ Arithmetic.one_ne_zero]

private theorem query_instance (m u prev : V) :
    replace 0 (num u) (imp (qf 3 ![num m, variableTerm 0] inRange) prev) =
      imp (qf 3 ![num m, num u] inRange) (replace 0 (num u) prev) := by
  simp only [sub_imp, replace_qf_zero, map₂, sub_num, sub_variableTerm, if_true]

private theorem eval_range (m u : V) : Semiformula.Evalbm V ![m,u] inRange ↔
    ∃ x, u = replace 0 (num x) m := by simp [inRange]

private theorem eval_terminal (base : Semisentence ℒₒᵣ 2) (k w m : V) :
    Semiformula.Evalbm V ![k,w,m] (terminal base) ↔
      Sent w ∧ Sent (allQ 0 m) ∧ Semiformula.Evalbm V ![k, imp (allQ 0 m) w] base := by
  simp [terminal, map₂]

private theorem numQuote {T : V → Prop} (cl : Clauses T) (a : Fin n → V) (φ : Semisentence ℒₒᵣ n) :
    T (qf 3 (fun i => num (a i)) φ) ↔ Semiformula.Evalbm V a φ := by
  simpa only [val_num] using truth_qf_num cl 3 φ (fun i => num (a i)) (fun i => num_closed _)

private theorem truth_query {T : V → Prop} (cl : Clauses T) (m prev : V) (s : Sent (query (num m) prev)) :
    T (query (num m) prev) ↔ ∀ x : V, T (replace 0 (num (replace 0 (num x) m)) prev) := by
  rw [query, cl.allQ _ _ s]
  have each (u : V) : T (replace 0 (num u) (imp (qf 3 ![num m, variableTerm 0] inRange) prev)) ↔
      ((∃ x, u = replace 0 (num x) m) → T (replace 0 (num u) prev)) := by
    have hs := sentInstance s u
    change Sent (replace 0 (num u) (imp (qf 3 ![num m,variableTerm 0] inRange) prev)) at hs
    rw [query_instance] at hs ⊢
    obtain ⟨h₁,h₂⟩ := (sent_imp_iff _ _).mp hs
    rw [cl.toAtomBool.impl h₁ h₂]
    have h := (numQuote cl ![m,u] inRange).trans (eval_range m u)
    rw [map₂] at h; rw [h]
  simp only [each]
  exact ⟨fun H x => H _ ⟨x,rfl⟩, fun H _ ⟨x,e⟩ => e ▸ H x⟩

/-- The local truth equation for every internal successor index. -/
theorem truth_atCode_succ {T : V → Prop} (cl : Clauses T) (base : Semisentence ℒₒᵣ 2) (n k w : V) :
    T (atCode base (n+1) k w) ↔ T (atCode base n k w) ∨ Sent w ∧ ∃ m,
      Sent (allQ 0 m) ∧ (∀ x, T (atCode base n k (replace 0 (num x) m))) ∧
      Semiformula.Evalbm V ![k,imp (allQ 0 m) w] base := by
  let prev := template base n k
  have hp : Only 0 prev := only_template base k n
  have hs : Sent (exQ 1 (body base k w (variableTerm 1) prev)) := closedCritical base k w prev ▸
    sentInstance (sent_all (only_critical base k prev hp)) w
  have he (m : V) : Sent (body base k w (num m) prev) := by
    have := sent_of_sent_allQ (sent_of_sent_neg hs) (num_closed m)
    rwa [body_instance base k w m prev hp] at this
  have bodyTruth (m : V) : T (body base k w (num m) prev) ↔
      (Sent w ∧ Sent (allQ 0 m) ∧ Semiformula.Evalbm V ![k,imp (allQ 0 m) w] base) ∧
       ∀ x : V, T (atCode base n k (replace 0 (num x) m)) := by
    obtain ⟨s₁, s₂⟩ := sent_of_sent_and (he m)
    rw [body, cl.and _ _ s₁ s₂, truth_query cl _ _ s₂]
    have h := (numQuote cl ![k,w,m] (terminal base)).trans (eval_terminal base k w m)
    rw [map₃] at h
    rw [h]
    rfl
  change T (replace 0 (num w) (template base (n+1) k)) ↔ _
  rw [template_succ, sub_or, closedCritical]
  change T (Code.or (atCode base n k w) (exQ 1 (body base k w (variableTerm 1) prev))) ↔ _
  rw [cl.toAtomBool.disj (sent_atCode base n k w) hs,
    ((wclauses_num_iff T).mpr cl).truth_exQ witnessClass_num hs]
  apply or_congr_right
  constructor
  · rintro ⟨t, ⟨m,rfl⟩, h⟩
    rw [body_instance base k w m prev hp, bodyTruth] at h
    exact ⟨h.1.1,m,h.1.2.1,h.2,h.1.2.2⟩
  · rintro ⟨sw,m,sm,h,hb⟩
    exact ⟨num m,⟨m,rfl⟩, (body_instance base k w m prev hp).symm ▸ (bodyTruth m).mpr ⟨⟨sw,sm,hb⟩,h⟩⟩

/-- A constant matrix puts an inherited conclusion into last-rule form at
every internal successor. The only required fact about the terminal test is
that it accepts the ordinary logical theorem `(∀x w) → w` for this sentence. -/
theorem truth_atCode_last {T : V → Prop} (cl : Clauses T) (base : Semisentence ℒₒᵣ 2)
    (n k w : V) (hw : Sent w)
    (allElim : Semiformula.Evalbm V ![k,imp (allQ 0 w) w] base) :
    T (atCode base (n+1) k w) ↔ ∃ m, Sent (allQ 0 m) ∧
      (∀ x, T (atCode base n k (replace 0 (num x) m))) ∧
      Semiformula.Evalbm V ![k,imp (allQ 0 m) w] base := by
  rw [truth_atCode_succ cl]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact ⟨w, sent_all (fun x r _ => hw x r), fun x => (hw 0 (num x)).symm ▸ h, allElim⟩
    · exact h
  · exact fun h => Or.inr ⟨hw,h⟩

/-- For an arbitrary standard `n` this is the operational interpretation of the
uniformly generated formula, on arbitrary internal parameters. -/
theorem truth_atCode_standard {T : V → Prop} (cl : Clauses T) (base : Semisentence ℒₒᵣ 2)
    (n : ℕ) (k w : V) : T (atCode base (n : V) k w) ↔
      Level (fun k w => Semiformula.Evalbm V ![k,w] base) n k w := by
  induction n generalizing w with
  | zero =>
    change T (replace 0 (num w) (template base 0 k)) ↔ _
    rw [template_zero, replace_qf_zero, map₂, sub_num, sub_variableTerm, if_pos rfl]
    have hn := (numQuote cl ![k,w] (stage base 0)).trans (eval_stage base 0 k w)
    rwa [map₂] at hn
  | succ n ih => simp only [Nat.cast_succ, truth_atCode_succ cl, ih, Level]

/-- §3, the standard finite-level soundness implication for the actual program
that also builds the nonstandard templates. The input is ordinary terminal
reflection, as used in the manuscript. -/
theorem generated_sound {T : V → Prop} (cl : Clauses T) (base : Semisentence ℒₒᵣ 2) (k : V)
    (ordinary : ∀ w, Sent w → Semiformula.Evalbm V ![k,w] base → T w)
    (n : ℕ) (w : V) : T (atCode base (n : V) k w) → T w :=
  fun h => level_sound cl _ k ordinary n w ((truth_atCode_standard cl base n k w).mp h)

end PropSnd.NumeralRule.Internal
