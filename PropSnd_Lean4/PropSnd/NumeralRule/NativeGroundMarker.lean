import PropSnd.NumeralRule.NativeGroundReadout
import PropSnd.NumeralRule.NativeLobObjectPR
import PropSnd.NumeralRule.CountableCofinalRegularity

/-! Assemble on the original arithmetic domain. We never require a
comparison of two PA proof numberings, an upper-bound theorem for
arbitrary sentences, or preservation of unbounded quantifiers along an
initial embedding. -/
namespace PropSnd.NumeralRule.NativeRankSource
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Arithmetic.Object
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PositiveHistory CountableWitness WitnessVectorBase NamedEncode
open ATPortableBounded
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

/-- Once the original named clauses, typing, and bounded induction
are known, its simultaneous REG follows by reflection in that very
predicate. The reflected implication uses the old native PA checker. -/
theorem raw_reg {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0) : Simul.Reg T := by
  have ty := (models_typing T).mp (ct.models_set (Or.inl (Or.inr (Set.mem_singleton _))))
  apply WitnessTable.ordinaryImpClosed_reg
  intro p q hq hpr ht
  obtain ⟨d,hd⟩ := hpr
  exact checked_imp ct (ty _ ht) hq ((FinitePAProof.proof_empty _ _).mpr hd) ht

theorem raw_reg_provable : CT0 ⊢ regSentence := by
  refine proveIn Cbase_sub_CT0 _ ?_
  intro W _ _ T _ ct
  exact models_regSentence.mpr (raw_reg ct)

theorem same_theory (φ : Sentence L) : rigidityTheory ⊢ φ ↔ CT0 ⊢ φ := by
  constructor
  · intro h
    refine proveIn Cbase_sub_CT0 _ ?_
    intro W _ _ T _ ct
    exact sound! h ((models_rigidityTheory T).mpr ⟨ct,raw_reg ct⟩)
  · intro h
    refine proveIn (Cbase_sub_CT0.trans Set.subset_union_left) _ ?_
    intro W _ _ T _ hT
    exact sound! h ((models_rigidityTheory T).mp hT).1

theorem ground_model {S : V → Prop} (g : GroundTruth (groundLanguage V) S) :
    (expanded (nativeTruthPullback S)).toStruc ⊧* rigidityTheory :=
  (models_rigidityTheory _).mpr ⟨ground_ct0 g,raw_reg (ground_ct0 g)⟩

/-- Any single literal hit on a model with the ground reading refutes
the old no-hit theorem. This argument does not use countability. -/
theorem ground_not_proves {S : V → Prop} (g : GroundTruth (groundLanguage V) S)
    (test : Program) {p : V} (hit : test.eval p = 1) :
    ¬ rigidityTheory ⊢ cutoffNoHit test := by
  intro h
  exact (cutoffNoHit_iff _ test).mp (sound! h (ground_model g)) p hit

/-- Leastness and nonstandardness in the witness model suffice for
the standard-input computation claim, for the very same program. -/
theorem standard_of_least (test : Program) {p : V} (large : Nonstandard p)
    (first : ∀ j < p, test.eval j ≠ 1) :
    ∀ n : ℕ, (test.eval n : ℕ) ≠ 1 := by
  intro n hit
  apply first _ (large n)
  rw [program_eval_nat_cast,hit,Nat.cast_one]

theorem ground_result {S : V → Prop} (g : GroundTruth (groundLanguage V) S)
    (test : Program) {p : V} (large : Nonstandard p) (hit : test.eval p = 1)
    (first : ∀ j < p, test.eval j ≠ 1) : Conclusion test :=
  of_cutoff test (standard_of_least test large first) (ground_not_proves g test hit)

/-- Retain the given arithmetic carrier, the exact chosen p and the
canonical table selected by the ground pullback. Neither completeness
nor a change of the arithmetic domain is needed for this witness. -/
theorem ground_reversal [Countable V] {S : V → Prop} (g : GroundTruth (groundLanguage V) S)
    (test : Program) {p : V} (large : Nonstandard p) (hit : test.eval p = 1)
    (first : ∀ j < p, test.eval j ≠ 1) :
    ∃ z, nativeTruthPullback S (signedPrefix p z) ∧
      ∃ U : V → Prop, (expanded U).toStruc ⊧* rigidityTheory ∧
        (expanded fun s => U ((rhoActual test descentMajorant).eval s)).toStruc ⊧* rigidityTheory ∧
        ∃ r, Reversal test U p z r := by
  have ct := ground_ct0 g
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  have ind : (expanded (nativeTruthPullback S)).toStruc ⊧ inductionSentenceRaw sourceCodingB :=
    ct.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
  obtain ⟨z,chosen,_⟩ := unique_true_signedPrefix (ground_clauses g) θ ind p
  exact ⟨z,chosen.2,same_domain ct test all_checked p z large hit first chosen⟩

theorem raw_preserves {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0) (test : Program) :
    let S := fun s => T ((rhoActual test descentMajorant).eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S :=
  preserves_checked ct (raw_reg ct) test

theorem raw_compositional (test : Program) :
    CT0 ⊢ compositionalPreimage (rhoActual test descentMajorant) :=
  (same_theory _).mp (compositional_checked test)

end
end PropSnd.NumeralRule.NativeRankSource
