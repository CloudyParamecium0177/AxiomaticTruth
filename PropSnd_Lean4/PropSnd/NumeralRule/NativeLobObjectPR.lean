import PropSnd.NumeralRule.NativeParityInitPR
import PropSnd.NumeralRule.NativeNegativeOmega
import PropSnd.NumeralRule.PositiveHistoryObject
import PropSnd.NumeralRule.PositiveHistoryCutoffSource

/-! From the actual PA proof generator to the object and model claims.
There are two distinct least numbers: p is the first test hit, and r+1
is the first failure of the rank hierarchy based on the true prefix.
The latter value is retained through the initialization and coverage
proofs; r is not chosen by overspill in a different theory. -/
namespace PropSnd.NumeralRule.NativeRankSource
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Arithmetic.Object
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PositiveHistory WitnessVectorBase CountableWitness
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem first_covers {U : V → Prop} (ct : (expanded U).toStruc ⊧* CT0)
    (p z r : V) (pref : U (signedPrefix p z)) (first : FirstOdd U p z r)
    (s : V) (ps : p ≤ s) :
    Nonempty (CoveredHistory U descentMajorant s p (Code.neg (Code.eqn 0 0))
      (historySeed p z) (historySeedBound p z)) := by
  have cl := extractClauses U (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  have ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB :=
    ct.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
  let R := r-3
  have three : (3:V) ≤ r := (first.large 3).le
  have er : R+3 = r := tsub_add_cancel_of_le three
  have cap : R+3 ≤ p := by rw [er]; exact (lt_add_one r).le.trans first.bound
  have hsource : U (Internal.atCode vectorNamedProvability (R+3+1) (vectorPrefixTheory p z)
      (Code.neg (Code.eqn 0 0))) := by
    have hit := first.hit
    rw [Parity.q_exact,FreeGenerator.atCode_eq] at hit
    rwa [er]
  have hinit : ¬ U (Internal.atCode vectorNamedProvability (R+3) (historySeed p z)
      (Code.neg (Code.eqn 0 0))) := by
    rw [historySeed_vector_exact,er]
    exact first.consistent
  exact boxed_history_coverage_from_initial ct cl θ ind p z R s ps cap pref hsource hinit

theorem preserves {U : V → Prop} (ct : (expanded U).toStruc ⊧* CT0)
    (reg : Simul.Reg U) (test : Program) (adj : Adjacent U) :
    let S := fun s => U ((rhoActual test descentMajorant).eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S := by
  apply rhoActual_CT0REG_of_uniform_coverage ct reg test descentMajorant descentMajorant_single
  intro p z _ _ chosen active
  obtain ⟨r,first⟩ := even_seed ct adj p z chosen.2 active
  exact first_covers ct p z r chosen.2 first

abbrev AllAdjacent : Prop :=
  ∀ {W : Type} [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] {U : W → Prop},
    (expanded U).toStruc ⊧* CT0 → Adjacent U

theorem all_by_truth : AllAdjacent := fun {_} _ _ {_} ct => adjacent_by_truth ct

theorem all_by_program (gen : Program)
    (h : (𝗣𝗔 : ArithmeticTheory) ⊢ NativeStepProgram.stepVerification vectorNamedProvability gen) :
    AllAdjacent := fun {_} _ _ {_} ct => adjacent_by_program ct gen h

theorem compositional (test : Program) (adj : AllAdjacent) :
    rigidityTheory ⊢ compositionalPreimage (rhoActual test descentMajorant) := by
  apply proves_compositionalPreimage
  intro W _ _ U hu
  obtain ⟨ct,reg⟩ := (models_rigidityTheory U).mp hu
  exact (models_rigidityTheory _).mpr (preserves ct reg test (adj ct))

/-- A stronger witness than disagreement alone: it names the active
sentence, its own unique prefix table and the adjacent pair of ranks. -/
structure Reversal (test : Program) (U : V → Prop) (p z r : V) : Prop where
  cutoff : Nonstandard p
  found : test.eval p = 1
  least : ∀ j < p, test.eval j ≠ 1
  canonical : CanonicalSignTable p z
  accepted : U (signedPrefix p z)
  unique : ∀ y, CanonicalSignTable p y ∧ U (signedPrefix p y) → y = z
  rank : FirstOdd U p z r
  sentence : Sent (vectorSigma p z 1)
  above : p ≤ vectorSigma p z 1
  yes : U (vectorSigma p z 1)
  no : ¬U ((rhoActual test descentMajorant).eval (vectorSigma p z 1))

theorem same_domain [Countable V] {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    (test : Program) (adj : AllAdjacent) (p z : V)
    (hp : Nonstandard p) (hit : test.eval p = 1) (least : ∀ j < p, test.eval j ≠ 1)
    (chosen : CanonicalSignTable p z ∧ T (signedPrefix p z)) :
    ∃ U : V → Prop, (expanded U).toStruc ⊧* rigidityTheory ∧
      (expanded fun s => U ((rhoActual test descentMajorant).eval s)).toStruc ⊧* rigidityTheory ∧
      ∃ r, Reversal test U p z r := by
  obtain ⟨U,ctU,regU,choice,unique,active⟩ := countable_odd_source_of_standardConsistency
    ct p z hp chosen.1 (odd_seed ct (adj ct) p z hp chosen.2)
  obtain ⟨r,first⟩ := even_seed ctU (adj ctU) p z choice.2 active
  have cl := extractClauses U (ctU.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ctU)
  have ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB :=
    ctU.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
  obtain ⟨ctS,regS,yes,no⟩ := rhoActual_CT0REG_and_disagree_of_coverage ctU cl θ ind test
    descentMajorant descentMajorant_single p z hit least choice unique active
    (first_covers ctU p z r choice.2 first)
  exact ⟨U,(models_rigidityTheory _).mpr ⟨ctU,regU⟩,
    (models_rigidityTheory _).mpr ⟨ctS,regS⟩,r,hp,hit,least,choice.1,choice.2,unique,
    first,vectorSigma_sent p z 1,vectorSigma_ge p z 1,yes,no⟩

def Countermodel (test : Program) : Prop :=
  ∃ (W : Type) (_ : ORingStructure W) (_ : W ⊧ₘ* 𝗣𝗔) (_ : Countable W) (U : W → Prop),
    (expanded U).toStruc ⊧* rigidityTheory ∧
      (expanded fun s => U ((rhoActual test descentMajorant).eval s)).toStruc ⊧* rigidityTheory ∧
      ∃ p z r, Reversal test U p z r

theorem countermodel (test : Program) (adj : AllAdjacent)
    (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1)
    (hn : ¬ rigidityTheory ⊢ cutoffNoHit test) : Countermodel test := by
  obtain ⟨W,arith,pa,count,T,ct,_,p,z,hp,hit,first,canon,pref⟩ :=
    countable_cutoff_source test std hn
  letI : ORingStructure W := arith
  letI : W ⊧ₘ* 𝗣𝗔 := pa
  letI : Countable W := count
  obtain ⟨U,hU,hS,r,rev⟩ := same_domain ct test adj p z hp hit first ⟨canon,pref⟩
  exact ⟨W,arith,pa,count,U,hU,hS,p,z,r,rev⟩

theorem not_rigid {test : Program} (hm : Countermodel test) :
    ¬ rigidityTheory ⊢ rigiditySentence (rhoActual test descentMajorant) := by
  obtain ⟨W,arith,pa,_,U,hU,_,p,z,r,rev⟩ := hm
  letI : ORingStructure W := arith
  letI : W ⊧ₘ* 𝗣𝗔 := pa
  exact not_proves_rigiditySentence _ U hU _ rev.sentence rev.yes rev.no

/-- This implication discharges the rank and source-truth arguments.
The arithmetic no-hit gate is left visible for the selected test. -/
def Conclusion (test : Program) : Prop :=
  let ρ := rhoActual test descentMajorant
  Primrec (Native.run ρ) ∧
    (∀ n : ℕ, ρ.eval n = n) ∧
    (𝗣𝗔 ⊢ Tags.idempotenceSentence ρ) ∧
    (𝗣𝗔 ⊢ preservesSentenceCodes ρ) ∧
    (rigidityTheory ⊢ compositionalPreimage ρ) ∧
    (¬ rigidityTheory ⊢ rigiditySentence ρ) ∧ Countermodel test

theorem assemble (test : Program) (adj : AllAdjacent)
    (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1)
    (hn : ¬ rigidityTheory ⊢ cutoffNoHit test) : Conclusion test := by
  have hm := countermodel test adj std hn
  exact ⟨rhoActual_primrec test descentMajorant,
    fun n => BoundedCutoff.retract_of_no_hit _ _ _ (fun j _ => std j),
    rhoActual_paIdempotent test descentMajorant,
    rhoBox_paPreservesSentenceCodes test,
    compositional test adj,not_rigid hm,hm⟩

/-- The four literal proof generators used in initialization, together
with LOW and the exact Omega specialization of STEP. These are internal
PA proof-checker assertions, not assumptions on a truth predicate. -/
theorem rank_certificates :
    ((𝗣𝗔 : ArithmeticTheory) ⊢ NativeD1Wire.lobVerification) ∧
    ((𝗣𝗔 : ArithmeticTheory) ⊢ NativeDeductive.dirVerification false) ∧
    ((𝗣𝗔 : ArithmeticTheory) ⊢ NativeD2Literal.verification) ∧
    ((𝗣𝗔 : ArithmeticTheory) ⊢ NativeStepProgram.stepVerification
      vectorNamedProvability NativeNegative.gen) ∧
    ((𝗣𝗔 : ArithmeticTheory) ⊢ NativeNegative.omegaVerification) ∧
    ((𝗣𝗔 : ArithmeticTheory) ⊢ NativeLow.verifiesNativeLow vectorNamedProvability) :=
  ⟨NativeD1Wire.paVerifiesLob, NativeDeductive.paVerifiesDirection false,
    NativeD2Literal.paVerifiesD2, NativeNegative.paVerifiesStep,
    NativeNegative.paVerifiesOmega, NativeLow.paVerifiesNativeLow _⟩

theorem all_checked : AllAdjacent :=
  all_by_program NativeNegative.gen rank_certificates.2.2.2.1

theorem preserves_checked {U : V → Prop} (ct : (expanded U).toStruc ⊧* CT0)
    (reg : Simul.Reg U) (test : Program) :
    let S := fun s => U ((rhoActual test descentMajorant).eval s)
    (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S :=
  preserves ct reg test (all_checked ct)

theorem compositional_checked (test : Program) :
    rigidityTheory ⊢ compositionalPreimage (rhoActual test descentMajorant) :=
  compositional test all_checked

theorem of_cutoff (test : Program) (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1)
    (hn : ¬ rigidityTheory ⊢ cutoffNoHit test) : Conclusion test :=
  assemble test all_checked std hn

theorem rigid_of_no_hit (test : Program) (h : rigidityTheory ⊢ cutoffNoHit test) :
    rigidityTheory ⊢ rigiditySentence (rhoActual test descentMajorant) := by
  refine proveIn (Cbase_sub_CT0.trans Set.subset_union_left) _ ?_
  intro W _ _ U _ hU
  have no : ∀ j : W, test.eval j ≠ 1 := (cutoffNoHit_iff U test).mp (sound! h hU)
  apply (rigidity_sentence_iff _ _).mpr
  intro s _
  rw [rhoActual,BoundedCutoff.retract_of_no_hit _ _ _ (fun j _ => no j)]

/-- For a test that never fires on a standard input, the remaining
arithmetic condition is necessary as well as sufficient. -/
theorem cutoff_iff (test : Program) (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1) :
    Conclusion test ↔ ¬ rigidityTheory ⊢ cutoffNoHit test := by
  refine ⟨?_,of_cutoff test std⟩
  rintro ⟨_,_,_,_,_,nrig,_⟩ h
  exact nrig (rigid_of_no_hit test h)

theorem rigidity_iff (test : Program) (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1) :
    (rigidityTheory ⊢ rigiditySentence (rhoActual test descentMajorant)) ↔
      (rigidityTheory ⊢ cutoffNoHit test) := by
  refine ⟨?_,rigid_of_no_hit test⟩
  intro h
  by_contra hn
  obtain ⟨_,_,_,_,_,nrig,_⟩ := (cutoff_iff test std).mpr hn
  exact nrig h

end
end PropSnd.NumeralRule.NativeRankSource
