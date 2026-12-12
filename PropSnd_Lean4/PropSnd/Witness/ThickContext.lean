import PropSnd.Witness.ContextChoiceAxioms
import PropSnd.Definability.NonprimeSkolem

namespace PropSnd.Witness.ContextSelector.Thick
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Arithmetic.Object
open Code ContextIteration
open private leastGraph evalLeastGraph leastUnique from PropSnd.Definability.NonprimeSkolem
open private vEval cEval wEval from PropSnd.Witness.ContextChoiceAxioms
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- PA-provable arbitrarily long intervals in A. -/
def thickAx (A : Semisentence ℒₒᵣ 1) : Sentence ℒₒᵣ :=
  “∀ b, ∃ h, ∀ i < b, !A (h+i)”

def offsetRel (A : Semisentence ℒₒᵣ 1) : Semisentence ℒₒᵣ 2 :=
  “h b. ∀ i < b, !A (h+i)”

def offsetGraph (A : Semisentence ℒₒᵣ 1) : OuterGraph.Graph :=
  leastGraph (n := 1) (offsetRel A)

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem offsetEval (A : Semisentence ℒₒᵣ 1) (h b : V) :
    Semiformula.Evalbm V ![h,b] (offsetRel A) ↔ ∀ i < b, Wof A (h+i) := by
  simp [offsetRel, wEval A]

theorem offsetTotal (A : Semisentence ℒₒᵣ 1) : ProvablyFunctional (offsetGraph A) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  apply (models_totalSentence _).mpr
  intro b
  exact leastUnique (offsetRel A) ![b]

private theorem offsetGood (A : Semisentence ℒₒᵣ 1) (hA : 𝗣𝗔 ⊢ thickAx A) (b : V) :
    ∀ i < b, Wof A (fnOf (offsetGraph A) b+i) := by
  have hmod := models_of_provable (inferInstanceAs (V ⊧ₘ* 𝗣𝗔)) hA
  have hex : ∃ h : V, Semiformula.Evalbm V ![h,b] (offsetRel A) := by
    have hh : ∀ b : V, ∃ h : V, ∀ i < b, Wof A (h+i) := by
      simpa [thickAx, models_iff, wEval A] using hmod
    obtain ⟨h, hh⟩ := hh b
    exact ⟨h, (offsetEval A h b).mpr hh⟩
  have known := (fnOf_spec (offsetTotal A) b (fnOf (offsetGraph A) b : V)).mpr rfl
  rcases (evalLeastGraph (offsetRel A) ![b] _).mp known with h | h
  · exact (offsetEval A _ b).mp h.1
  · exact (h.2 hex).elim

/-- At values in A only the unary numeral is admitted. Away from A, all
closed terms of that value are admitted. -/
def witnessFormula (A : Semisentence ℒₒᵣ 1) : Semisentence ℒₒᵣ 1 :=
  “t. !closedTermF t ∧ ∃ v, !valueF v t ∧ (!A v → !(Program.num .arg).graph t v)”

private theorem witnessEval (A : Semisentence ℒₒᵣ 1) (t : V) :
    Wof (witnessFormula A) t ↔ Code.ClosedTerm t ∧ (Wof A (value t) → t = num (value t)) := by
  simp [Wof, witnessFormula, (Program.impl (V := V) (Program.num .arg)).spec.iff, Program.eval]
  have h : (fun _ : Fin 1 => value t) = ![value t] := by funext i; have h : i = 0 := Subsingleton.elim _ _; subst i; rfl
  rw [h]
  intro _; rfl

theorem thickWitnessClass (A : Semisentence ℒₒᵣ 1) : WitnessClassAx (witnessFormula A) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  constructor
  · apply provable_of_models.{0}
    intro M _ _
    exact (models_closedAx _).mpr fun t ht => ((witnessEval A t).mp ht).1
  · apply provable_of_models.{0}
    intro M _ _
    apply (models_coverAx _).mpr
    intro a
    exact ⟨num a, (witnessEval A _).mpr ⟨num_closed a, fun _ => by simp⟩, val_num a⟩

private def choicesP : Program :=
  .pair (.succTerm (.varTerm .zero))
    (.pair (.num (.fst .arg)) (Program.table (.plus Program.par Program.k) (.snd .arg) (.fst .arg)))

def choiceGraph (A : Semisentence ℒₒᵣ 1) : OuterGraph.Graph :=
  “c b. ∃ h, !(offsetGraph A) h b ∧ !(binaryApp choicesP) c h b”

private theorem choiceRead (A : Semisentence ℒₒᵣ 1) (b c : V) :
    Semiformula.Evalbm V ![c,b] (choiceGraph A) ↔ c = choicesP.eval ⟪fnOf (offsetGraph A) b,b⟫ := by
  have ha (v : Fin 2 → V) : Semiformula.Evalbm V v (offsetGraph A) ↔ v 0 = fnOf (offsetGraph A) (v 1) := by
    simpa only [← Matrix.fun_eq_vec_two (v := v)] using fnOf_spec (offsetTotal A) (v 1) (v 0)
  simp [choiceGraph, ha]

theorem choiceTotal (A : Semisentence ℒₒᵣ 1) : ProvablyFunctional (choiceGraph A) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  apply (models_totalSentence _).mpr
  intro b
  exact ⟨_, (choiceRead A b _).mpr rfl, fun z hz => (choiceRead A b z).mp hz⟩

private noncomputable def vals (b h : V) : V := Program.tab (.plus Program.par Program.k) b h

private theorem valsEntry (b h i : V) (hi : i < b) : nth (vals b h) i = h+i := by
  rw [vals, Program.tab_entry _ _ _ _ hi]
  simp [Program.par, Program.k]

private theorem choiceValue (A : Semisentence ℒₒᵣ 1) (b : V) :
    fnOf (choiceGraph A) b =
      ⟪Code.succ (variableTerm 0),⟪num (fnOf (offsetGraph A) b),vals b (fnOf (offsetGraph A) b)⟫⟫ := by
  rw [(choiceRead A b _).mp ((fnOf_spec (choiceTotal A) b _).mpr rfl)]
  simp [choicesP, vals, Program.table, Program.tab, Program.loop, Program.succTerm, Program.tag, Code.succ]

private theorem unary_iter (h i : V) :
    iter 0 (Code.succ (variableTerm 0)) i (num h) = num (i+h) := by
  induction i using paInd
  · arith_def
  case z => simp
  case step i ih =>
    rw [iter_succ, ih, sub_succ, sub_variableTerm, if_pos rfl]
    rw [show i+1+h = i+h+1 by ac_rfl]
    exact (shift_succ (i+h) 0).symm

private theorem thickSpec (A : Semisentence ℒₒᵣ 1) (hA : 𝗣𝗔 ⊢ thickAx A) :
    ChoiceSpec (V := V) (Wof (witnessFormula A)) (choiceGraph A) := by
  intro b _ C u e h
  rw [choiceValue, pair_ext_iff, pair_ext_iff] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  let h₀ : V := fnOf (offsetGraph A) b
  refine ⟨?_, num_closed _, ?_, ?_, ?_, ?_⟩
  · intro x r hx
    simp [Ne.symm hx]
  · simp only [unary_iter, val_num]
    exact ne_of_lt (by
      simpa [add_assoc, add_comm, add_left_comm] using
        lt_add_of_pos_right (b+h₀) (factorial_pos b))
  · intro i hi
    rw [unary_iter]
    exact (witnessEval A _).mpr ⟨num_closed _, fun _ => by simp⟩
  · intro i hi
    rw [unary_iter, val_num, valsEntry b h₀ i hi, add_comm]
  · intro i hi w hw hv
    rw [valsEntry b h₀ i hi] at hv
    have hm := offsetGood (V := V) A hA b i hi
    rw [unary_iter, add_comm i h₀]
    exact (((witnessEval A w).mp hw).2 (hv.symm ▸ hm)).trans (congrArg num hv)

theorem thickChoicesPA (A : Semisentence ℒₒᵣ 1) (hA : 𝗣𝗔 ⊢ thickAx A) :
    𝗣𝗔 ⊢ choicesAx (witnessFormula A) (choiceGraph A) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  exact (choicesAx_models (V := M) _ _ (choiceTotal A)).mpr (thickSpec A hA)

/-- The printed thick-set witness example, with no REG and assignment-based PS:
unary numerals at values in A, all names elsewhere. -/
theorem thick_deductive_equivalence (A : Semisentence ℒₒᵣ 1) (hA : 𝗣𝗔 ⊢ thickAx A)
    (φ : Sentence L) :
    (CTminusW (witnessFormula A) + {assignmentSnd}) ⊢ φ ↔ CT0W (witnessFormula A) ⊢ φ :=
  context_original_assignment_equivalence _ (thickWitnessClass A) _ (choiceTotal A) (thickChoicesPA A hA) φ

end PropSnd.Witness.ContextSelector.Thick
