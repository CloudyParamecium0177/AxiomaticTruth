import PropSnd.NumeralRule.Interpretation

/-! The two-free-variable Paper IV generator. All arithmetic equations,
including specialization, apply to arbitrary internal indices. -/
namespace PropSnd.NumeralRule.FreeGenerator
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness Code
open private bname_ne from PropSnd.Witness.Generator

private def two : Program := .plus .one .one
private def initialSlots : Fin 2 → Program := ![.varTerm two, .varTerm .zero]
private def terminalSlots : Fin 3 → Program := ![.varTerm two, .varTerm .zero, .varTerm .one]
private def rangeSlots : Fin 2 → Program := ![.varTerm .one, .varTerm .zero]

def stepProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  let a := qfP 3 terminalSlots (Internal.terminal base)
  let b := qfP 3 rangeSlots Internal.inRange
  .disj Program.acc (.exQ .one (.conj a (.allQ .zero (.imp b Program.acc))))

def pProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .call (.recN (qfP 3 initialSlots (stage base 0)) (stepProgram base)) (.pair .arg .zero)

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def p (base : Semisentence ℒₒᵣ 2) (i : V) : V := (pProgram base).eval i

noncomputable def critical (base : Semisentence ℒₒᵣ 2) (prev : V) : V :=
  exQ 1 (Code.and (qf 3 ![variableTerm 2,variableTerm 0,variableTerm 1] (Internal.terminal base))
    (allQ 0 (imp (qf 3 ![variableTerm 1,variableTerm 0] Internal.inRange) prev)))

private theorem map₂ {α β : Type*} (f : α → β) (x y : α) :
    (fun i => f (![x,y] i)) = ![f x,f y] := by
  funext i; match i with
  | ⟨0,_⟩ | ⟨1,_⟩ => rfl

private theorem map₃ {α β : Type*} (f : α → β) (x y z : α) :
    (fun i => f (![x,y,z] i)) = ![f x,f y,f z] := by
  funext i; match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl

private theorem eval_initialSlots (v : V) :
    (fun i => (initialSlots i).eval v) = ![variableTerm 2,variableTerm 0] := by
  funext i; match i with
  | ⟨0,_⟩ => simp [initialSlots,two,one_add_one_eq_two]
  | ⟨1,_⟩ => simp [initialSlots]

private theorem eval_terminalSlots (v : V) :
    (fun i => (terminalSlots i).eval v) = ![variableTerm 2,variableTerm 0,variableTerm 1] := by
  funext i; match i with
  | ⟨0,_⟩ => simp [terminalSlots,two,one_add_one_eq_two]
  | ⟨1,_⟩ => simp [terminalSlots]
  | ⟨2,_⟩ => simp [terminalSlots]

private theorem eval_rangeSlots (v : V) :
    (fun i => (rangeSlots i).eval v) = ![variableTerm 1,variableTerm 0] := by
  funext i; match i with
  | ⟨0,_⟩ => simp [rangeSlots]
  | ⟨1,_⟩ => simp [rangeSlots]

theorem p_zero (base : Semisentence ℒₒᵣ 2) :
    p (V := V) base 0 = qf 3 ![variableTerm 2,variableTerm 0] (stage base 0) := by
  simp [p,pProgram,eval_qfP,eval_initialSlots]

theorem p_succ (base : Semisentence ℒₒᵣ 2) (i : V) :
    p base (i+1) = Code.or (p base i) (critical base (p base i)) := by
  unfold p pProgram
  simp only [Program.eval_call, Program.eval_pair, Program.eval_arg, Program.eval_zero]
  rw [Program.eval_rec_succ]
  simp [stepProgram,critical,eval_qfP,eval_terminalSlots,eval_rangeSlots,Program.acc]

private theorem replace_qf_two (r : V) (a : Fin n → V) (φ : Semisentence ℒₒᵣ n) :
    replace 2 r (qf 3 a φ) = qf 3 (fun i => replaceTerm 2 r (a i)) φ :=
  replace_qf_slot bb (fun m => by simpa using bname_ne (V := V) 2 (by decide) m) r a φ

theorem instantiate_critical (base : Semisentence ℒₒᵣ 2) (k prev : V) :
    replace 2 (num k) (critical base prev) =
      Internal.critical base k (replace 2 (num k) prev) := by
  simp [critical,Internal.critical,exQ,Code.sub_neg,sub_allQ,sub_and,sub_imp,
    replace_qf_two,map₂,map₃,sub_variableTerm,
    show (0:V)≠2 from by exact_mod_cast (by decide : (0:ℕ)≠2),
    show (1:V)≠2 from by exact_mod_cast (by decide : (1:ℕ)≠2)]

/-- Literal equality after closing K, certified by internal arithmetic induction. -/
theorem instantiate_K (base : Semisentence ℒₒᵣ 2) (k : V) :
    ∀ i : V, replace 2 (num k) (p base i) = Internal.template base i k := by
  intro i
  induction i using paInd
  · unfold p Internal.template
    arith_def
  case z =>
    rw [p_zero,Internal.template_zero,replace_qf_two,map₂]
    simp [sub_variableTerm,show (0:V)≠2 from by exact_mod_cast (by decide : (0:ℕ)≠2)]
  case step i ih =>
    rw [p_succ,Internal.template_succ,sub_or,instantiate_critical,ih]

def OnlyKW (q : V) : Prop := ∀ z r, z ≠ 0 → z ≠ 2 → replace z r q = q

private theorem critical_onlyKW (base : Semisentence ℒₒᵣ 2) {prev : V} (h : OnlyKW prev) :
    OnlyKW (critical base prev) := by
  intro z r hz0 hz2
  have h0 : (0:V) ≠ z := hz0.symm
  have h2 : (2:V) ≠ z := hz2.symm
  unfold critical exQ
  simp only [Code.sub_neg,sub_allQ]
  split
  · rfl
  · next h1 =>
    have hfixT : replace z r (qf 3 ![variableTerm (2:V),variableTerm 0,variableTerm 1]
        (Internal.terminal base)) = qf 3 ![variableTerm (2:V),variableTerm 0,variableTerm 1]
        (Internal.terminal base) := by
      apply replace_qf_fixed
      intro j; match j with
      | ⟨0,_⟩ => simp [h2]
      | ⟨1,_⟩ => simp [h0]
      | ⟨2,_⟩ => simp [h1]
    have hfixR : replace z r (qf 3 ![variableTerm (1:V),variableTerm 0]
        Internal.inRange) = qf 3 ![variableTerm (1:V),variableTerm 0] Internal.inRange := by
      apply replace_qf_fixed
      intro j; match j with
      | ⟨0,_⟩ => simp [h1]
      | ⟨1,_⟩ => simp [h0]
    rw [sub_and,sub_allQ,if_neg h0,sub_imp,h z r hz0 hz2,hfixT,hfixR]

theorem p_onlyKW (base : Semisentence ℒₒᵣ 2) : ∀ i : V, OnlyKW (p base i) := by
  intro i
  induction i using paInd
  · unfold OnlyKW p; arith_def
  case z =>
    rw [p_zero]
    intro z r hz0 hz2
    apply replace_qf_fixed
    intro j; match j with
    | ⟨0,_⟩ => simp [hz2.symm]
    | ⟨1,_⟩ => simp [hz0.symm]
  case step i ih =>
    rw [p_succ]
    intro z r hz0 hz2
    rw [sub_or,ih z r hz0 hz2,critical_onlyKW base ih z r hz0 hz2]

noncomputable def atCode (base : Semisentence ℒₒᵣ 2) (i k w : V) : V :=
  replace 0 (num w) (replace 2 (num k) (p base i))

theorem atCode_eq (base : Semisentence ℒₒᵣ 2) (i k w : V) :
    atCode base i k w = Internal.atCode base i k w := by
  unfold atCode Internal.atCode
  rw [instantiate_K]

def atProgram (base : Semisentence ℒₒᵣ 2) : Program :=
  .replace .zero (.num (.snd (.snd .arg)))
    (.replace two (.num (.fst (.snd .arg))) (.call (pProgram base) (.fst .arg)))

@[simp] theorem eval_atProgram (base : Semisentence ℒₒᵣ 2) (i k w : V) :
    (atProgram base).eval ⟪i,⟪k,w⟫⟫ = atCode base i k w := by
  simp [atProgram,atCode,p,two,one_add_one_eq_two]

theorem pProgram_primrec (base : Semisentence ℒₒᵣ 2) : Primrec (Native.run (pProgram base)) :=
  Native.run_primrec _

theorem atProgram_primrec (base : Semisentence ℒₒᵣ 2) : Primrec (Native.run (atProgram base)) :=
  Native.run_primrec _

theorem sent_atCode (base : Semisentence ℒₒᵣ 2) (i k w : V) :
    Sent (atCode base i k w) :=
  (atCode_eq base i k w).symm ▸ Internal.sent_atCode base i k w

end PropSnd.NumeralRule.FreeGenerator
