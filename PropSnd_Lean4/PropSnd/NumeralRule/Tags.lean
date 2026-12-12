import PropSnd.Witness.Functional
import PropSnd.Arithmetic.PrimitiveRecursive

/-! # The syntactic idempotence construction at the end of paper IV

For any program `η` and decision program `active`, attach an exactly
recognizable tag `η(t) ∧ (t̄ = t̄)`. This separates the final PA argument
from the choice of the particular ordinary proof test and history predicate.
The decoder is total on every input. Reconstructing and comparing the entire
tag rejects malformed equalities, noncanonical names, or incorrect left sides.
-/

namespace PropSnd.NumeralRule.Tags
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def tagProgram (η : Program) : Program := .conj η (.eqn (.num .arg) (.num .arg))

/-- Decode the right term of the right equality, evaluating it with all free variables set to zero. -/
def decodeProgram : Program :=
  let right := Program.snd (.quot .arg (.constant 4))
  let term := Program.snd (.quot right (.constant 4))
  .byCode valueStep term .zero

def rangeTest (η : Program) : Program :=
  .testAnd (.call .sentenceTest decodeProgram) (.testEq (.call (tagProgram η) decodeProgram) .arg)

def retractProgram (η active : Program) : Program :=
  .condEq (.testAnd .sentenceTest (.testEq active .one)) .one
    (.condEq (rangeTest η) .one .arg (tagProgram η)) .arg

@[simp] theorem eval_tagProgram (η : Program) (t : V) :
    (tagProgram η).eval t = Code.and (η.eval t) (eqn (num t) (num t)) := by simp [tagProgram]

@[simp] theorem decode_tag (η : Program) (t : V) :
    decodeProgram.eval ((tagProgram η).eval t) = t := by
  let n := Code.num t
  have e : (Code.eqn n n) / 4 = ⟪n,n⟫ := by
    simp [Code.eqn]
  have a : (Code.and (η.eval t) (Code.eqn n n)) / 4 = ⟪η.eval t, Code.eqn n n⟫ := by
    simpa [Code.and] using Code.tag_div ⟪η.eval t, Code.eqn n n⟫ 2 (by decide)
  rw [eval_tagProgram]
  change value (π₂ ((π₂ ((Code.and (η.eval t) (eqn n n)) / 4)) / 4)) = t
  simp [a, e, n]

/-- Exact range test in every PA model, including nonstandard inputs. -/
theorem rangeTest_iff (η : Program) (s : V) : (rangeTest η).eval s = 1 ↔
    ∃ t, Sent t ∧ (tagProgram η).eval t = s := by
  simp only [rangeTest, Program.andPass, Program.eval_call, Program.sentencePass,
    Program.eqPass, Program.eval_arg]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨t, ht, rfl⟩
    simpa only [decode_tag] using And.intro ht (rfl : (tagProgram η).eval t = _)

open Classical in
theorem retract_cases (η active : Program) (s : V) :
    (retractProgram η active).eval s = if Sent s ∧ active.eval s = 1 then
      if ∃ t, Sent t ∧ (tagProgram η).eval t = s then s else (tagProgram η).eval s else s := by
  simp only [retractProgram, Program.eval_condEq, Program.eval_one, Program.andPass,
    Program.sentencePass, Program.eqPass, Program.eval_arg, rangeTest_iff]

/-- The entire range of the tag on legal inputs is fixed. -/
theorem retract_tag (η active : Program) {s : V} (hs : Sent s) :
    (retractProgram η active).eval ((tagProgram η).eval s) = (tagProgram η).eval s := by
  rw [retract_cases]; split
  · exact if_pos ⟨s, hs, rfl⟩
  · rfl

/-- No hypotheses on either input program are needed for idempotence. -/
theorem retract_idempotent (η active : Program) (s : V) :
    (retractProgram η active).eval ((retractProgram η active).eval s) = (retractProgram η active).eval s := by
  generalize hv : (retractProgram η active).eval s = y
  rw [retract_cases] at hv
  split at hv
  · next ha => split at hv
               · next ht => subst y; rw [retract_cases, if_pos ha, if_pos ht]
               · subst y; exact retract_tag _ _ ha.1
  · next hn => subst y; rw [retract_cases]; exact if_neg hn

/-- PA proves idempotence for the program graphs with no semantic assumptions. -/
def idempotenceSentence (p : Program) : Sentence ℒₒᵣ :=
  “∀ x y z, !p.graph y x → !p.graph z y → z = y”

theorem paIdempotent (η active : Program) : 𝗣𝗔 ⊢ idempotenceSentence (retractProgram η active) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simpa [idempotenceSentence, models_iff, (Program.impl (V := M) (retractProgram η active)).spec.iff] using
    retract_idempotent (V := M) η active

theorem retract_primrec (η active : Program) : Primrec (Native.run (retractProgram η active)) :=
  Native.run_primrec _

theorem paRetractTotal (η active : Program) : ProvablyFunctional (retractProgram η active).graph.val :=
  provablyFunctional_program _

/-- The output is a legal sentence when `η` sends sentences to sentences. -/
theorem retract_preserves_sent (η active : Program) (legal : ∀ t : V, Sent t → Sent (η.eval t))
    {s : V} (hs : Sent s) : Sent ((retractProgram η active).eval s) := by
  rw [retract_cases]; split
  · split
    · exact hs
    · rw [eval_tagProgram]
      exact sentAnd _ _ (legal s hs) (sentZ s s)
  · exact hs

private theorem truth_tag {T : V → Prop} (ab : AtomBool T) {η : Program} {t : V}
    (h : Sent (η.eval t)) : T ((tagProgram η).eval t) ↔ T (η.eval t) := by
  have se : Sent (eqn (num t) (num t)) := sentZ t t
  rw [eval_tagProgram, ab.and _ _ h se, ab.atom _ _ (num_closed _) (num_closed _)]
  simp

/-- The tagged program induces the same change of truth as `η` once its input
action is stable on the new predicate, as established before the paper's final
syntactic construction. The two predicates need only the equality/Boolean clauses here. -/
theorem truth_retract (η active : Program) {U : V → Prop}
    (legal : ∀ t : V, Sent t → Sent (η.eval t))
    (fixed : ∀ s : V, ¬(Sent s ∧ active.eval s = 1) → η.eval s = s)
    (ab : AtomBool U) (ab' : AtomBool (fun t => U (η.eval t)))
    (stable : ∀ t : V, U (η.eval (η.eval t)) ↔ U (η.eval t))
    (s : V) : U ((retractProgram η active).eval s) ↔ U (η.eval s) := by
  rw [retract_cases]
  split
  · next h =>
    split
    · next hr =>
      obtain ⟨t, ht, rfl⟩ := hr
      have u := truth_tag ab (legal t ht)
      have s' := truth_tag ab' (legal t ht)
      exact u.trans ((s'.trans (stable t)).symm)
    · exact truth_tag ab (legal s h.1)
  · next h => rw [fixed s h]

end PropSnd.NumeralRule.Tags
