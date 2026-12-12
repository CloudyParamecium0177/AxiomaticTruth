import PropSnd.Witness.HornerContext
import PropSnd.Witness.ContextChoiceAxioms

namespace PropSnd.Witness.ContextIteration
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Euclidean digit extraction with the literal, unsimplified Horner append.
The first digit uses only the unary numeral, never an append to zero. -/
private def hornerStep : Program :=
  let q := Program.quot Program.k Program.par
  Program.condEq q .zero (.num Program.k)
    (.addTerm (.mulTerm (.entry Program.acc q) (.num Program.par))
      (.num (.modulo Program.k Program.par)))

private def hornerProgram : Program :=
  Program.byCode hornerStep (.snd .arg) (.fst .arg)

noncomputable def hornerNumeral (k n : V) : V := hornerProgram.eval ⟪k,n⟫

instance hornerNumeral_defined :
    Language.DefinableFunction₂ ℒₒᵣ (hornerNumeral (V := V)) := by
  unfold hornerNumeral
  arith_def

private theorem horner_recursion (k n : V) (hk : 1 < k) :
    hornerNumeral k n =
      if n / k = 0 then num n
      else Code.add (Code.mul (hornerNumeral k (n/k)) (num k)) (num (n%k)) := by
  classical
  have hn : hornerNumeral k n =
      if n/k = 0 then num n
      else Code.add (Code.mul (nth (Program.tab hornerStep n k) (n/k)) (num k)) (num (n%k)) := by
    unfold hornerNumeral hornerProgram
    rw [Program.eval_below]
    simp [hornerStep, Program.k, Program.par, Program.acc, Program.addTerm, Program.mulTerm,
      Program.tag, Code.add, Code.mul, Code.num]
  rw [hn]
  split
  · rfl
  · rename_i h
    have hn0 : 0 < n := lt_of_le_of_ne (zero_le _) (fun h' => h (by simp [← h']))
    rw [Program.tab_entry _ _ _ _ (div_lt_of_pos_of_one_lt hn0 hk)]
    have he : hornerNumeral k (n/k) =
        hornerStep.eval ⟪n/k, ⟪Program.tab hornerStep (n/k) k,k⟫⟫ := by
      unfold hornerNumeral hornerProgram
      rw [Program.eval_below]
      simp
    rw [he]

/-- All single digits, including zero, use their unary codes. -/
theorem hornerNumeral_digit (k n : V) (hk : 1 < k) (hn : n < k) :
    hornerNumeral k n = num n := by
  rw [horner_recursion k n hk, if_pos (div_eq_zero_of_lt _ hn)]

/-- Appending any actual digit to a positive prefix gives exactly the
designated Horner term, without simplification at digit zero. -/
theorem hornerNumeral_append (k q r : V) (hk : 1 < k) (hq : 0 < q) (hr : r < k) :
    hornerNumeral k (q*k+r) = Code.add (Code.mul (hornerNumeral k q) (num k)) (num r) := by
  rw [horner_recursion _ _ hk, div_mul_add _ _ hr, if_neg (ne_of_gt hq), mod_mul_add_of_lt _ _ hr]

/-- The full digit compiler is closed and has the intended value on every
internal input, not just powers of the radix. -/
theorem hornerNumeral_correct (k : V) (hk : 1 < k) :
    ∀ n : V, Code.ClosedTerm (hornerNumeral k n) ∧ value (hornerNumeral k n) = n := by
  apply paStrong
  · unfold Code.ClosedTerm
    arith_def
  intro n ih
  rw [horner_recursion k n hk]
  split
  · exact ⟨num_closed _, val_num _⟩
  · rename_i h
    have hn : 0 < n := lt_of_le_of_ne (zero_le _) (fun h' => h (by simp [← h']))
    obtain ⟨hc,hv⟩ := ih _ (div_lt_of_pos_of_one_lt hn hk)
    constructor
    · intro v r; simp [Code.sub_add, Code.sub_mul, hc v r]
    · simpa [hv, mul_comm] using div_add_mod n k

def hornerWitness (k t : V) : Prop := ∃ n, t = hornerNumeral k n

theorem hornerWitness_class (k : V) (hk : 1 < k) :
    PropSnd.Witness.WitnessClass (hornerWitness k) := by
  constructor
  · rintro t ⟨n,rfl⟩
    exact (hornerNumeral_correct k hk n).1
  · intro n
    exact ⟨hornerNumeral k n, ⟨n,rfl⟩, (hornerNumeral_correct k hk n).2⟩

theorem hornerWitness_unique (k n t : V) (hk : 1 < k)
    (hw : hornerWitness k t) (hv : value t = n) : t = hornerNumeral k n := by
  obtain ⟨m,rfl⟩ := hw
  rw [← hv, (hornerNumeral_correct k hk m).2]

/-- The literal (N(k^i)=E^i(\bar 1)) of the manuscript. This uses the
full designated numeral of an arbitrary input, not the sparse witness class. -/
theorem hornerNumeral_zeroChain (x k : V) (hk : 1 < k) :
    ∀ n, hornerNumeral k (hornerZeroValue x k n) =
      iter x (hornerContext x k) n (num 1) := by
  intro n
  induction n using paInd
  · unfold hornerZeroValue
    arith_def
  case z => simpa using hornerNumeral_digit k 1 hk hk
  case step n ih =>
    have hp : 0 < hornerZeroValue x k n := by
      rcases zero_or_succ n with rfl | ⟨i,rfl⟩
      · simp
      · exact (zero_le _).trans_lt (hornerZeroValue_strictMono x k hk (by simp : i < i+1))
    have hd := hornerNumeral_append k (hornerZeroValue x k n) 0 hk hp ((_root_.zero_lt_one (α := V)).trans hk)
    rw [add_zero] at hd
    rw [hornerZeroValue_succ, hd, ih, iter_succ]
    simp [hornerContext, Code.sub_add, Code.sub_mul, Code.num]

end PropSnd.Witness.ContextIteration

namespace PropSnd.Witness.ContextIteration
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Arithmetic.Object
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness.ContextSelector
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def fixedRadixP (k : ℕ) : Program :=
  .call hornerProgram (.pair (.constant k) .arg)

/-- The original truth language quantifies over exactly the full designated
Horner numerals at this fixed radix. -/
def hornerWitnessFormula (k : ℕ) : Semisentence ℒₒᵣ 1 :=
  “t. ∃ a, !(fixedRadixP k).graph.val t a”

theorem hornerWitnessFormula_eval (k : ℕ) (t : V) :
    Wof (hornerWitnessFormula k) t ↔ hornerWitness (k : V) t := by
  simp [Wof, hornerWitnessFormula, hornerWitness,
    (Program.impl (V := V) (fixedRadixP k)).spec.iff]
  simp [fixedRadixP, hornerNumeral]

theorem hornerWitnessClassAx (k : ℕ) (hk : 1 < k) :
    WitnessClassAx (hornerWitnessFormula k) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  constructor
  · apply provable_of_models.{0}
    intro M _ _
    exact (models_closedAx _).mpr fun t ht =>
      (hornerWitness_class (k : M) (by exact_mod_cast hk)).1 t ((hornerWitnessFormula_eval _ _).mp ht)
  · apply provable_of_models.{0}
    intro M _ _
    apply (models_coverAx _).mpr
    intro a
    obtain ⟨t,ht,hv⟩ := (hornerWitness_class (k : M) (by exact_mod_cast hk)).2 a
    exact ⟨t,(hornerWitnessFormula_eval _ _).mpr ht,hv⟩

private def radixPowerP (k : ℕ) : Program :=
  .recN .one (.times Program.acc (.constant k))

private theorem radixPower_eval (k : ℕ) (n : V) :
    (radixPowerP k).eval ⟪n, (0 : V)⟫ = hornerZeroValue 0 (k : V) n := by
  induction n using paInd
  · unfold hornerZeroValue
    arith_def
  case z => simp [radixPowerP]
  case step n ih =>
    rw [hornerZeroValue_succ]
    simpa [radixPowerP, Program.acc] using congrArg (· * (k : V)) ih

private def radixValueRow (k : ℕ) : Program :=
  .call (radixPowerP k) (.pair Program.k .zero)

private noncomputable def radixValues (k : ℕ) (b : V) : V :=
  Program.tab (radixValueRow k) b 0

private theorem radixValues_entry (k : ℕ) (b i : V) (hi : i < b) :
    nth (radixValues k b) i = hornerZeroValue 0 (k : V) i := by
  rw [radixValues, Program.tab_entry _ _ _ _ hi]
  simpa [radixValueRow, Program.k] using radixPower_eval k i

private def radixChoiceP (k : ℕ) : Program :=
  .pair (.addTerm (.mulTerm (.varTerm .zero) (.num (.constant k))) .zero)
    (.pair (.num .one) (Program.table (radixValueRow k) .arg .zero))

def radixChoiceGraph (k : ℕ) : OuterGraph.Graph := (radixChoiceP k).graph.val

private theorem radixChoice_eval (k : ℕ) (b c : V) :
    Semiformula.Evalbm V ![c,b] (radixChoiceGraph k) ↔
      c = ⟪hornerContext 0 (k : V),⟪num 1,radixValues k b⟫⟫ := by
  rw [radixChoiceGraph, (Program.impl (V := V) (radixChoiceP k)).spec.iff]
  simp [radixChoiceP, radixValues, hornerContext, Program.table, Program.tab, Program.loop,
    Program.addTerm, Program.mulTerm, Program.varTerm, Program.tag, Code.add, Code.mul,
    variableTerm]

theorem radixChoice_total (k : ℕ) : ProvablyFunctional (radixChoiceGraph k) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  apply (models_totalSentence _).mpr
  intro b
  exact ⟨_, (radixChoice_eval k b _).mpr rfl, (fun z hz => (radixChoice_eval k b z).mp hz)⟩

private theorem radixChoice_spec (k : ℕ) (hk : 1 < k) :
    ChoiceSpec (V := V) (Wof (hornerWitnessFormula k)) (radixChoiceGraph k) := by
  intro b _ C u e he
  have h := (radixChoice_eval k b _).mp ((fnOf_spec (radixChoice_total k) b _).mpr rfl)
  rw [h, pair_ext_iff, pair_ext_iff] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  have hk' : (1 : V) < k := by exact_mod_cast hk
  refine ⟨hornerContext_only _ _, num_closed _, horner_endpoint_distinct _ _ _ _ hk' (factorial_pos b), ?_, ?_, ?_⟩
  · intro i _
    apply (hornerWitnessFormula_eval _ _).mpr
    exact ⟨_,(hornerNumeral_zeroChain 0 (k : V) hk' i).symm⟩
  · intro i hi
    exact (radixValues_entry k b i hi).symm
  · intro i hi t ht hv
    rw [radixValues_entry _ _ _ hi] at hv
    exact (hornerWitness_unique _ _ _ hk' ((hornerWitnessFormula_eval _ _).mp ht) hv).trans
      (hornerNumeral_zeroChain 0 _ hk' i)

theorem hornerChoicesPA (k : ℕ) (hk : 1 < k) :
    𝗣𝗔 ⊢ choicesAx (hornerWitnessFormula k) (radixChoiceGraph k) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  exact (choicesAx_models (V := M) _ _ (radixChoice_total k)).mpr (radixChoice_spec k hk)

/-- Paper II §5.1's full-radix example, on the original predicate, with typing
and without REG, for all sentences in the truth language. -/
theorem horner_assignment_equivalence (k : ℕ) (hk : 1 < k) (φ : Sentence L) :
    (CTminusW (hornerWitnessFormula k) + {assignmentSnd}) ⊢ φ ↔
      CT0W (hornerWitnessFormula k) ⊢ φ :=
  context_original_assignment_equivalence (hornerWitnessFormula k) (hornerWitnessClassAx k hk)
    (radixChoiceGraph k) (radixChoice_total k) (hornerChoicesPA k hk) φ

end PropSnd.Witness.ContextIteration
