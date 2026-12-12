import PropSnd.NumeralRule.NativeExistentialPA
import PropSnd.NumeralRule.NativeExistentialBridge
import PropSnd.NumeralRule.PositiveHistoryObjectCutoffGate

/-!
# Single-test retractions on the primitive-existential grammar

For the fixed retraction algorithm, hit existence on a *given* countable
PA carrier with a CT₀ expansion is equivalent to existence of a separating
pair of truth predicates there. The source predicate may change. In the
object theories, rigidity is provable iff no hit is provable. The criterion
requires that the test never fires on the standard naturals. It says
nothing about transformations outside this family.

This module imports neither concrete marker construction.
-/
namespace PropSnd.NumeralRule.NativeExistential
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness Code PositiveHistory
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 200000

def conjugate (p : Program) : Program := .call dualP (.call p dualP)
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem conjugate_preimage (p : Program) (T : V → Prop) :
    (fun s => T ((conjugate p).eval s)) = pull (fun s => pull T (p.eval s)) := rfl

end
end PropSnd.NumeralRule.NativeExistential

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness Code PositiveHistory NativeExistential
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 6000
set_option maxHeartbeats 240000

-- Retain the original names of the marker-independent transport laws.
theorem conjugate_eval (p : Program) (s : V) :
    (conjugate p).eval s = dual (p.eval (dual s)) := rfl

theorem conjugate_standard (p : Program) (hp : ∀ k : ℕ, p.eval (k:V) = (k:V)) (n : ℕ) :
    (conjugate p).eval (n : V) = (n : V) := by
  have h : dual (n:V) = ((dual n : ℕ) : V) := program_eval_nat_cast dualP n
  rw [conjugate_eval,h,hp,← h,dual_twice]

theorem conjugate_off (p : Program) (hp : ∀ s : V, ¬Sent s → p.eval s = s)
    (s : V) (h : ¬Sent s) : (conjugate p).eval s = s := by
  rw [conjugate_eval,hp _ (mt (dual_sent s).mp h),dual_twice]

theorem conjugate_sent (p : Program) (hp : ∀ s : V, Sent s → Sent (p.eval s))
    (s : V) (h : Sent s) : Sent ((conjugate p).eval s) := by
  rw [conjugate_eval,dual_sent]
  exact hp _ ((dual_sent _).mpr h)

theorem conjugate_idempotent (p : Program) (hp : ∀ s : V, p.eval (p.eval s) = p.eval s)
    (s : V) : (conjugate p).eval ((conjugate p).eval s) = (conjugate p).eval s := by
  rw [conjugate_eval,conjugate_eval,dual_twice,hp]

theorem pa_sent_of (p : Program)
    (hp : ∀ (M : Type) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔], ∀ s : M, Sent s → Sent (p.eval s)) :
    𝗣𝗔 ⊢ preservesSentenceCodes p := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [preservesSentenceCodes,models_iff,(Program.impl (V:=M) p).spec.iff]
  exact hp M

theorem pa_off_of (p : Program)
    (hp : ∀ (M : Type) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔], ∀ s : M, ¬Sent s → p.eval s = s) :
    𝗣𝗔 ⊢ NativeExpanded.fixesOffSentence p := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [NativeExpanded.fixesOffSentence,models_iff,(Program.impl (V:=M) p).spec.iff]
  exact hp M

theorem pa_idem_of (p : Program)
    (hp : ∀ (M : Type) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔], ∀ s : M, p.eval (p.eval s) = p.eval s) :
    𝗣𝗔 ⊢ Tags.idempotenceSentence p := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [Tags.idempotenceSentence,models_iff,(Program.impl (V:=M) p).spec.iff]
  exact hp M


theorem run_of_standard (p : Program)
    (h : ∀ (M : Type) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔], ∀ n : ℕ, p.eval (n : M) = (n : M))
    (n : ℕ) : Native.run p n = n := by
  rw [Native.run_correct]
  simpa using h ℕ n

end
end PropSnd.NumeralRule.NativeTrace

namespace PropSnd.Rigidity.SingleTest
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness PropSnd.NumeralRule Code PositiveHistory NativeExistential
open NativeTrace CountableWitness NativeRankSource
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

/-- The concrete retraction. Both involutions act on raw codes. -/
def transform (test : Program) : Program :=
  conjugate (rhoActual test descentMajorant)

theorem fixed_standard (test : Program) (std : ∀ n : ℕ, test.eval n ≠ 1) (n : ℕ) :
    (transform test).eval (n : V) = (n : V) :=
  conjugate_standard _ (rhoBox_fixed_standard_of_nat_no_hit test std) n

theorem fixed_off (test : Program) (s : V) (h : ¬Sent s) :
    (transform test).eval s = s :=
  conjugate_off _ (rhoBox_fixes_nonsentence test) s h

theorem sent (test : Program) (s : V) (h : Sent s) :
    Sent ((transform test).eval s) :=
  conjugate_sent _ (fun _ => rhoActual_sent test descentMajorant) s h

theorem idempotent (test : Program) (s : V) :
    (transform test).eval ((transform test).eval s) = (transform test).eval s :=
  conjugate_idempotent _ (Tags.retract_idempotent
    (etaActual test descentMajorant) (BoundedCutoff.active test)) s

theorem pa_sent (test : Program) : 𝗣𝗔 ⊢ preservesSentenceCodes (transform test) :=
  pa_sent_of _ fun _ _ _ => sent test

theorem pa_off (test : Program) : 𝗣𝗔 ⊢ NativeExpanded.fixesOffSentence (transform test) :=
  pa_off_of _ fun _ _ _ => fixed_off test

theorem pa_idem (test : Program) : 𝗣𝗔 ⊢ Tags.idempotenceSentence (transform test) :=
  pa_idem_of _ fun _ _ _ => idempotent test

/-- No no-hit hypothesis is needed for model preservation. On the untyped
side the target is the raw preimage, not the trimmed predicate. -/
theorem preserves_universal (test : Program) (typed : Bool) {T : V → Prop}
    (h : (expanded T).toStruc ⊧* universalTheory typed) :
    (expanded fun s => T ((rhoActual test descentMajorant).eval s)).toStruc ⊧*
      universalTheory typed := by
  cases typed
  · have ct := NativeExpanded.untyped_preserves_test test (NativeExpanded.untyped_reg_model.mp h).1
    exact NativeExpanded.untyped_reg_model.mpr ⟨ct,NativeExpanded.untyped_reg ct⟩
  · exact (models_rigidityTheory _).mpr (raw_preserves ((models_rigidityTheory _).mp h).1 test)

theorem preserves (test : Program) (typed : Bool) {T : V → Prop}
    (h : (expanded T).toStruc ⊧* theory typed) :
    (expanded fun s => T ((transform test).eval s)).toStruc ⊧* theory typed := by
  rw [transform,conjugate_preimage]
  exact to_existential typed (preserves_universal test typed (to_universal typed h))

theorem compositional (test : Program) (typed : Bool) :
    theory typed ⊢ compPreimage (transform test) :=
  proves_compPreimage typed _ fun _ _ _ _ => preserves test typed

theorem interprets (test : Program) (typed : Bool) (σ : Sentence L) (h : theory typed ⊢ σ) :
    theory typed ⊢ substT (preimageTruth (transform test)) σ := by
  refine proveInPA (fun _ hm => Or.inl (Or.inl (Or.inl hm))) _ ?_
  intro W _ _ U hu
  apply (models_substT _ _ _).mpr
  rw [predOf_preimageTruth]
  exact sound! h (preserves test typed hu)

/-- Exact carrier-level witness, without selecting a particular test. -/
def Separates (ρ : Program) (U : V → Prop) : Prop :=
  let S := fun s => U (ρ.eval s)
  (∀ typed : Bool, (expanded U).toStruc ⊧* theory typed ∧
    (expanded S).toStruc ⊧* theory typed) ∧
  Simul.Reg U ∧ Simul.Reg S ∧
  ∃ e : V, Sent e ∧ (∀ n : ℕ, (n:V) < e) ∧ U e ∧ ¬ S e

def CountableSwitch (ρ : Program) : Prop :=
  ∃ (W : Type) (_ : ORingStructure W) (_ : W ⊧ₘ* 𝗣𝗔) (_ : Countable W)
    (T : W → Prop), Separates ρ T

/-- Keep the original carrier, least hit, sign table, rank and exact
separating code. The standard-input condition follows from leastness here. -/
theorem dual_reversal {test : Program} {U : V → Prop} {p z r : V}
    (ct : (expanded U).toStruc ⊧* CT0) (rev : Reversal test U p z r) :
    let T := pull U
    let T' := fun s => T ((transform test).eval s)
    let e := dual (vectorSigma p z 1)
    (∀ typed : Bool, (expanded T).toStruc ⊧* theory typed ∧
      (expanded T').toStruc ⊧* theory typed) ∧
    Simul.Reg T ∧ Simul.Reg T' ∧
    Sent e ∧ (∀ n : ℕ, (n:V) < e) ∧ T e ∧ ¬ T' e := by
  have source (t : Bool) : (expanded (pull U)).toStruc ⊧* theory t :=
    to_existential t ((universal_presentation t).of_typed ct)
  let a := vectorSigma p z 1
  have pos : pull U (dual a) := by rw [pull,dual_twice]; exact rev.yes
  have neg : ¬pull U ((transform test).eval (dual a)) := by
    rw [pull,transform,conjugate_eval,dual_twice,dual_twice]
    exact rev.no
  have fix := fixed_standard (V:=V) test (standard_of_least test rev.cutoff rev.least)
  exact ⟨fun t => ⟨source t,preserves test t (source t)⟩,
    ((models_theory true).mp (source true)).2.1,
    ((models_theory true).mp (preserves test true (source true))).2.1,
    (dual_sent a).mpr rev.sentence,
    NativeExpanded.changed_nonstandard _ fix (pull U) (dual a) pos neg,pos,neg⟩

theorem separates_of_reversal {test : Program} {U : V → Prop} {p z r : V}
    (ct : (expanded U).toStruc ⊧* CT0) (rev : Reversal test U p z r) :
    Separates (transform test) (pull U) := by
  obtain ⟨h,rg,rg',sep⟩ := dual_reversal ct rev
  exact ⟨h,rg,rg',dual (vectorSigma p z 1),sep⟩

theorem fixed_of_no_hit (test : Program) (hn : ∀ j : V, test.eval j ≠ 1) (s : V) :
    (transform test).eval s = s := by
  rw [transform,conjugate_eval,rhoActual,
    BoundedCutoff.retract_of_no_hit _ _ _ (fun j _ => hn j),dual_twice]

/-- The source on the left need not be a preassigned expansion on the
right. What is preserved here is the entire arithmetic carrier. -/
theorem carrier_iff [Countable V] (test : Program) (std : ∀ n : ℕ, test.eval n ≠ 1) :
    (∃ U : V → Prop, Separates (transform test) U) ↔
      (∃ T : V → Prop, (expanded T).toStruc ⊧* CT0) ∧ (∃ j : V, test.eval j = 1) := by
  constructor
  · rintro ⟨U,h,_,_,e,_,_,pos,neg⟩
    have hm := to_universal true (h true).1
    refine ⟨⟨pull U,((models_rigidityTheory _).mp hm).1⟩,?_⟩
    by_contra! hn
    exact neg (by change U ((transform test).eval e); rw [fixed_of_no_hit test hn]; exact pos)
  · rintro ⟨⟨T,ct⟩,j,hj⟩
    obtain ⟨p,hp,hit,first⟩ := nonstandard_least_cutoff_of_hit test std j hj
    have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
    have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
    have ind : (expanded T).toStruc ⊧ inductionSentenceRaw sourceCodingB :=
      ct.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
    obtain ⟨z,chosen,_⟩ := unique_true_signedPrefix cl θ ind p
    obtain ⟨U,hU,_,r,rev⟩ := same_domain ct test all_checked p z hp hit first chosen
    exact ⟨pull U,separates_of_reversal ((models_rigidityTheory U).mp hU).1 rev⟩

theorem countable_switch (test : Program) (std : ∀ n : ℕ, test.eval n ≠ 1)
    (hn : ¬ rigidityTheory ⊢ cutoffNoHit test) : CountableSwitch (transform test) := by
  obtain ⟨W,ar,pa,ct,U,hU,_,_,_,_,rev⟩ := countermodel test all_checked std hn
  exact ⟨W,ar,pa,ct,pull U,separates_of_reversal ((models_rigidityTheory _).mp hU).1 rev⟩

theorem not_rigid {ρ : Program} (sw : CountableSwitch ρ) (typed : Bool) :
    ¬ theory typed ⊢ rigiditySentence ρ := by
  intro h
  obtain ⟨W,ar,pa,_,U,models,_,_,e,hs,_,pos,neg⟩ := sw
  letI : ORingStructure W := ar
  letI : W ⊧ₘ* 𝗣𝗔 := pa
  exact neg (((rigidity_sentence_iff ρ U).mp (sound! h (models typed).1) e hs).mp pos)

/-- Arithmetic no-hit has the same provability status even when there
is no typing axiom. Trimming here changes only the auxiliary source. -/
theorem no_hit_iff (test : Program) (typed : Bool) :
    (theory typed ⊢ cutoffNoHit test) ↔ (CT0 ⊢ cutoffNoHit test) := by
  constructor
  · intro h
    refine proveIn Cbase_sub_CT0 _ ?_
    intro W _ _ T _ ct
    exact (cutoffNoHit_iff T test).mpr ((cutoffNoHit_iff (pull T) test).mp
      (sound! h (to_existential typed ((universal_presentation typed).of_typed ct))))
  · intro h
    refine proveInPA (fun _ hm => Or.inl (Or.inl (Or.inl hm))) _ ?_
    intro W _ _ U hu
    have h' := (models_universal typed).mp (to_universal typed hu)
    have ct := NativeExpanded.trim_model (NativeExpanded.untyped_model.mpr ⟨h'.1,h'.2.2.1⟩)
    exact (cutoffNoHit_iff U test).mpr ((cutoffNoHit_iff _ test).mp (sound! h ct))

theorem rigidity_iff (test : Program) (std : ∀ n : ℕ, test.eval n ≠ 1) (typed : Bool) :
    (theory typed ⊢ rigiditySentence (transform test)) ↔ (theory typed ⊢ cutoffNoHit test) := by
  constructor
  · intro h
    rw [no_hit_iff,←same_theory]
    by_contra hn
    exact not_rigid (countable_switch test std hn) typed h
  · intro h
    refine proveInPA (fun _ hm => Or.inl (Or.inl (Or.inl hm))) _ ?_
    intro W _ _ U hu
    have hn := (cutoffNoHit_iff U test).mp (sound! h hu)
    apply (rigidity_sentence_iff _ _).mpr
    intro s _
    rw [fixed_of_no_hit test hn]

/-- The fixed-program statement in the literal ∃ presentation. -/
def Counterexample (ρ : Program) : Prop :=
    Primrec (Native.run ρ) ∧ Primrec (fun n : ℕ => ρ.eval n) ∧
      ProvablyFunctional ρ.graph.val ∧
      (∀ n : ℕ, Native.run ρ n = n) ∧
      (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ), ρ.eval (n:V) = (n:V)) ∧
      (∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (s : V), ¬Sent s → ρ.eval s = s) ∧
      (𝗣𝗔 ⊢ preservesSentenceCodes ρ) ∧
      (𝗣𝗔 ⊢ Tags.idempotenceSentence ρ) ∧
      (𝗣𝗔 ⊢ NativeExpanded.fixesOffSentence ρ) ∧
      (∀ typed : Bool, (theory typed ⊢ compPreimage ρ) ∧
        (¬ theory typed ⊢ rigiditySentence ρ) ∧
        (∀ σ : Sentence L, theory typed ⊢ σ → theory typed ⊢ substT (preimageTruth ρ) σ) ∧
        ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (U : V → Prop),
          (expanded U).toStruc ⊧* theory typed →
          (expanded fun s => U (ρ.eval s)).toStruc ⊧* theory typed) ∧
      CountableSwitch ρ

/-- Retain a prescribed witness instead of reselecting it by completeness. -/
theorem of_switch (test : Program) (std : ∀ n : ℕ, test.eval n ≠ 1)
    (sw : CountableSwitch (transform test)) : Counterexample (transform test) :=
  ⟨Native.run_primrec _,(Native.run_primrec _).of_eq (Native.run_correct _),
    provablyFunctional_program _,run_of_standard _ (fun _ _ _ => fixed_standard test std),
    fun _ _ _ => fixed_standard test std,fun _ _ _ => fixed_off test,
    pa_sent test,pa_idem test,pa_off test,
    fun t => ⟨compositional test t,not_rigid sw t,interprets test t,
      fun _ _ _ _ => preserves test t⟩,sw⟩

/-- Exact criterion within this family only. In particular, the right
side is nonprovability in CT₀ of the *lifted arithmetic* sentence, not
merely nonprovability in PA. -/
theorem counterexample_iff (test : Program) (std : ∀ n : ℕ, test.eval n ≠ 1) :
    Counterexample (transform test) ↔ ¬ CT0 ⊢ cutoffNoHit test := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,h,_⟩ hp
    exact (h true).2.1 ((rigidity_iff test std true).mpr ((no_hit_iff test true).mpr hp))
  · intro h
    exact of_switch test std (countable_switch test std (fun hp => h ((same_theory _).mp hp)))

end
end PropSnd.Rigidity.SingleTest
