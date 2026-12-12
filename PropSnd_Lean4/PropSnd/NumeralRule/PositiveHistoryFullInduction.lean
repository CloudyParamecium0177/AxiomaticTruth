import PropSnd.NumeralRule.PositiveHistorySourceCoding

/-! Piecewise arithmetic coding gives the *full* original bounded
induction scheme. For each fixed bounded formula and target induction
index, its finitely many kinds of truth query admit a common internal
bound. Ordinary PA induction is applied only to the fixed arithmetic
reading of the table through that bound. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open scoped LO.FirstOrder.Arithmetic
open WitnessTable

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def envBound (w a : V) : Prop := ∀ i : V, nth w i ≤ a

private theorem envBound_adjoin {w a x b : V} (hw : envBound w a) (ha : a ≤ b) (hx : x ≤ b) :
    envBound (adjoin x w) b := by
  intro i
  rcases zero_or_succ i with rfl|⟨j,rfl⟩
  · simpa using hx
  · simpa using (hw j).trans ha

private def termCap : BTerm n → V → V
  | .var _, a => a
  | .zero, _ => 0
  | .succ t, a => termCap t a + 1
  | .add t u, a => termCap t a + termCap u a
  | .mul t u, a => termCap t a * termCap u a

private theorem termCap_spec (t : BTerm n) {w a : V} (h : envBound w a) :
    t.val w ≤ termCap t a := by
  induction t with
  | var i => simpa only [BTerm.val,BTerm.compile,termCap,Program.eval_entry,Program.eval_arg,Program.eval_constant]
      using h (i.val : V)
  | zero => exact le_rfl
  | succ t ih => exact add_le_add_right ih 1
  | add t u ih ih' => exact add_le_add ih ih'
  | mul t u ih ih' => exact mul_le_mul ih ih' (zero_le _) (zero_le _)

private def queryCap : BFormula n → V → V
  | .eqt _ _, _ => 0
  | .less _ _, _ => 0
  | .truth t, a => termCap t a
  | .neg p, a => queryCap p a
  | .conj p q, a => queryCap p a + queryCap q a
  | .exLt t p, a => queryCap p (a + termCap t a)

private theorem queryCap_spec {P Q : V → Prop}
    (p : BFormula n) (w a : V) (h : envBound w a)
    (agree : ∀ i ≤ queryCap p a, P i ↔ Q i) :
    p.holdsRaw P w ↔ p.holdsRaw Q w := by
  induction p generalizing w a with
  | eqt t u => rfl
  | less t u => rfl
  | truth t => exact agree _ (termCap_spec t h)
  | neg p ih => exact (ih w a h agree).not
  | conj p q ih ih' =>
    exact and_congr (ih w a h (fun i hi => agree i (hi.trans le_self_add)))
      (ih' w a h (fun i hi => agree i (hi.trans le_add_self)))
  | exLt t p ih =>
    simp only [BFormula.holdsRaw]
    refine exists_congr (fun x => and_congr_right (fun hx => ?_))
    apply ih (adjoin x w) (a + termCap t a)
      (envBound_adjoin h le_self_add (hx.le.trans ((termCap_spec t h).trans le_add_self)))
    exact agree

private theorem evalDef (p : BFormula n) (s : V) :
    Language.DefinablePred ℒₒᵣ (p.holdsRaw (fun x => nth s x = 1)) := by
  induction p with
  | eqt t u =>
    change Language.DefinablePred ℒₒᵣ (fun w : V => t.val w = u.val w)
    unfold BTerm.val
    arith_def
  | less t u =>
    change Language.DefinablePred ℒₒᵣ (fun w : V => t.val w < u.val w)
    unfold BTerm.val
    arith_def
  | truth t =>
    change Language.DefinablePred ℒₒᵣ (fun w : V => nth s (t.val w) = 1)
    unfold BTerm.val
    arith_def
  | neg p ih =>
    exact Language.Definable.not ih
  | conj p q ih ih' =>
    exact Language.Definable.and ih ih'
  | exLt t p ih =>
    simp only [BFormula.holdsRaw]
    let E := p.holdsRaw (fun x => nth s x = 1)
    haveI : Language.DefinablePred ℒₒᵣ E := ih
    change Language.DefinablePred ℒₒᵣ (fun w : V => ∃ i, i < t.val w ∧ E (adjoin i w))
    unfold BTerm.val
    apply Language.Definable.ex
    apply Language.Definable.and (by arith_def)
    arith_def

/-- Coding every bounded restriction gives every raw bounded induction
instance, with no compositionality or typing assumptions. -/
theorem raw_induction_of_bounded_entries {S : V → Prop}
    (tables : ∀ B : V, ∃ v, ∀ e ≤ B, S e ↔ nth v e = 1)
    (p : BFormula (n+1)) :
    (expanded S).toStruc ⊧ inductionSentenceRaw p := by
  apply (models_inductionSentenceRaw S p).mpr
  intro env initial step k
  let w := packV env
  let a := k+w
  let B := queryCap p a
  obtain ⟨s,tab⟩ := tables B
  let E := p.holdsRaw (fun x => nth s x = 1)
  haveI : Language.DefinablePred ℒₒᵣ E := evalDef p s
  have agree (x : V) (hx : x ≤ k) :
      p.holdsRaw S (adjoin x w) ↔ E (adjoin x w) := by
    apply queryCap_spec p (adjoin x w) a
      (envBound_adjoin (nth_le w) le_add_self (hx.trans le_self_add))
    exact tab
  have inRange : ∀ x : V, x ≤ k → E (adjoin x w) := by
    apply paInd
    · arith_def
    · intro hz
      exact (agree 0 hz).mp initial
    · intro x ih hx
      apply (agree (x+1) hx).mp
      have hx' : x ≤ k := (le_of_lt (lt_add_one x)).trans hx
      exact step x ((agree x hx').mpr (ih hx'))
  exact (agree k le_rfl).mpr (inRange k le_rfl)

/-- Explicit cofinal readout theorem for the mixed source/target table,
usable independently of the Θ- and full-induction applications. -/
theorem merged_bounded_entries {S U : V → Prop}
    (source : ∀ B : V, ∃ v, ∀ e ≤ B, U e ↔ nth v e = 1)
    (stable : ∀ e, ¬ Code.Sent e → (S e ↔ U e))
    (signs : ∀ B : V, ∃ v, ∀ e ≤ B, Code.Sent e → (S e ↔ bit v e = 1)) :
    ∀ B : V, ∃ v, ∀ e ≤ B, S e ↔ nth v e = 1 := by
  classical
  intro B
  obtain ⟨a,ha⟩ := signs B
  obtain ⟨c,hc⟩ := source B
  let comp : Program := .condEq (.call Program.sentenceTest Program.k) .one
    (.call (signBit (.fst .arg) (.snd .arg)) (.pair (.fst Program.par) Program.k))
    (.entry (.snd Program.par) Program.k)
  let v := Program.tab comp (B+1) ⟪π₁ a,c⟫
  refine ⟨v, fun e he => ?_⟩
  have hf : nth v e = if Code.Sent e then bit a e else nth c e := by
    unfold v
    rw [Program.tab_entry _ _ _ _ (lt_succ_iff_le.mpr he)]
    simp only [comp, Program.eval_condEq, Program.eval_call, Program.k, Program.par,
      Program.eval_fst, Program.eval_snd, Program.eval_arg, pi₁_pair, pi₂_pair,
      Program.eval_one, Program.sentencePass, Program.eval_entry, Program.eval_pair, bit]
  rw [hf]
  by_cases h : Code.Sent e
  · simpa [h] using ha e he h
  · simpa [h] using (stable e h).trans (hc e he)

/-- The induction endpoint with only the one raw source instance. This
also applies when the source does not satisfy typing. -/
theorem raw_induction_history_merge_of_ind {S U : V → Prop}
    (ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB)
    (stable : ∀ e, ¬ Code.Sent e → (S e ↔ U e))
    (signs : ∀ B : V, ∃ v, ∀ e ≤ B, Code.Sent e → (S e ↔ bit v e = 1))
    (p : BFormula (n+1)) :
    (expanded S).toStruc ⊧ inductionSentenceRaw p :=
  raw_induction_of_bounded_entries
    (merged_bounded_entries (raw_bounded_truth_table ind) stable signs) p

theorem raw_induction_history_merge_CT0 {S U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0)
    (stable : ∀ e, ¬ Code.Sent e → (S e ↔ U e))
    (signs : ∀ B : V, ∃ v, ∀ e ≤ B, Code.Sent e → (S e ↔ bit v e = 1))
    (p : BFormula (n+1)) :
    (expanded S).toStruc ⊧ inductionSentenceRaw p :=
  raw_induction_of_bounded_entries
    (merged_bounded_entries (raw_bounded_truth_table_CT0 ct) stable signs) p

/-- Once the composition-side premises are checked independently,
cofinal coding supplies the whole CT0 induction component. -/
theorem CT0_history_merge {S U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0)
    (comp : (expanded S).toStruc ⊧* CTminus)
    (stable : ∀ e, ¬ Code.Sent e → (S e ↔ U e))
    (signs : ∀ B : V, ∃ v, ∀ e ≤ B, Code.Sent e → (S e ↔ bit v e = 1)) :
    (expanded S).toStruc ⊧* CT0 := by
  letI : Structure L V := expanded S
  change V ⊧ₘ* CT0
  change V ⊧ₘ* CTminus at comp
  apply ModelsTheory.add_iff.mpr
  refine ⟨comp,?_⟩
  apply modelsTheory_iff.mpr
  rintro _ ⟨⟨n,p⟩,rfl⟩
  exact raw_induction_history_merge_CT0 ct stable signs p

end PropSnd.NumeralRule.PositiveHistory
