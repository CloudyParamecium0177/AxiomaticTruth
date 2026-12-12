import PropSnd.NumeralRule.PositiveHistorySourceBits
import PropSnd.Reflection.FoundationTruthChart

/-! Literal signed prefix conjunction L_z. Nonsentences are omitted, not
replaced by tautological conjuncts. The proof of its readout handles
ordinary as well as nonstandard-length prefix conjunctions. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Reflection WitnessTable
open scoped LO.FirstOrder.Arithmetic Classical
open Code

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def literalRow : Program :=
  .condEq (signBit (.fst .arg) (.snd .arg)) .one (.snd .arg) (.neg (.snd .arg))

noncomputable def literal (z i : V) : V := literalRow.eval ⟪z,i⟫

theorem literal_eval (z i : V) :
    literal z i = if (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 1 then i else Code.neg i := by
  simp [literal,literalRow,Program.neg,Program.tag,Code.neg]

theorem literal_sent (z : V) {i : V} (hi : Sent i) : Sent (literal z i) := by
  rw [literal_eval]
  split
  · exact hi
  · exact sentNeg _ hi

def signedPrefixSeed : Program := .eqn .zero .zero

def signedPrefixStep : Program :=
  .condEq (.call Program.sentenceTest Program.k) .one
    (.conj Program.acc (.call literalRow (.pair Program.par Program.k))) Program.acc

/-- Takes its bound in the first and the stored prefix z in the second argument. -/
def signedPrefixP : Program :=
  .loop (.fst .arg) (.snd .arg) signedPrefixSeed signedPrefixStep

noncomputable def signedPrefix (n z : V) : V := signedPrefixP.eval ⟪n,z⟫

theorem signedPrefix_zero (z : V) : signedPrefix 0 z = zeroEq := by
  simp [signedPrefix,signedPrefixP,signedPrefixSeed,Program.loop,Program.eqn,Program.tag,zeroEq,Code.eqn]

theorem signedPrefix_succ (n z : V) :
    signedPrefix (n+1) z = if Sent n then Code.and (signedPrefix n z) (literal z n) else signedPrefix n z := by
  simp [signedPrefix,signedPrefixP,signedPrefixStep,Program.loop,Program.acc,Program.par,Program.k,
    Program.conj,Program.tag,Code.and,literal]

local instance : Language.DefinableFunction₂ ℒₒᵣ (signedPrefix (V:=V)) := by
  unfold signedPrefix
  arith_def

theorem signedPrefix_sent (z : V) : ∀ n, Sent (signedPrefix n z) := by
  apply paInd
  · arith_def
  · rw [signedPrefix_zero]
    exact sentZeroEq
  · intro n ih
    rw [signedPrefix_succ]
    split
    · next h => exact sentAnd _ _ ih (literal_sent z h)
    · exact ih


private def prefixImpliesP : Program :=
  let z := Program.fst .arg
  let j := Program.fst (.snd .arg)
  let i := Program.snd (.snd .arg)
  .condEq (.minus i j) .zero signedPrefixSeed
    (.imp (.call signedPrefixP (.pair i z)) (.call literalRow (.pair z j)))

private theorem prefixImplies_eval (z j i : V) :
    prefixImpliesP.eval ⟪z,⟪j,i⟫⟫ =
      if i ≤ j then zeroEq else Code.imp (signedPrefix i z) (literal z j) := by
  simp [prefixImpliesP,signedPrefix,literal,signedPrefixSeed,Program.eqn,Program.imp,
    Program.neg,Program.conj,Program.tag,zeroEq,Code.imp,Code.eqn,PropSnd.Sequent.Connectives.imp,
    Code.conn,Code.neg,Code.and]

theorem truth_signedPrefix {U : V → Prop} (cl : Clauses U) (ind : ThetaInduction U) (n z : V) :
    U (signedPrefix n z) ↔ ∀ j < n, Sent j → U (literal z j) := by
  have top : U (zeroEq : V) := by simpa [zeroEq] using cl.atomTrue
  have step (i : V) (h : Sent i) :
      U (signedPrefix (i+1) z) ↔ U (signedPrefix i z) ∧ U (literal z i) := by
    rw [signedPrefix_succ,if_pos h,cl.and _ _ (signedPrefix_sent z i) (literal_sent z h)]
  have skip (i : V) (h : ¬ Sent i) :
      U (signedPrefix (i+1) z) ↔ U (signedPrefix i z) := by
    rw [signedPrefix_succ,if_neg h]
  constructor
  · intro goal j hj hs
    let f : V → V := fun i => prefixImpliesP.eval ⟪z,⟪j,i⟫⟫
    haveI : Language.DefinableFunction₁ ℒₒᵣ f := by
      unfold f
      arith_def
    have ftruth {i : V} (hi : j < i) :
        U (f i) ↔ (U (signedPrefix i z) → U (literal z j)) := by
      rw [show f i = _ from prefixImplies_eval z j i, if_neg (not_le_of_gt hi)]
      exact cl.toAtomBool.impl (signedPrefix_sent z i) (literal_sent z hs)
    have all := definable_truth_trace ind f (n+1) (by
      intro i _ ih
      by_cases hle : i ≤ j
      · simpa [f,prefixImplies_eval,hle] using top
      · have hi : j < i := lt_of_not_ge hle
        have hnz : i ≠ 0 := fun e => by simp [e] at hi
        obtain ⟨k,rfl⟩ := (zero_or_succ i).resolve_left hnz
        apply (ftruth hi).mpr
        intro ht
        by_cases hk : Sent k
        · have hland := (step k hk).mp ht
          rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h|rfl
          · exact (ftruth h).mp (ih k (lt_add_one _)) hland.1
          · exact hland.2
        · have jt : j < k :=
            (lt_or_eq_of_le (lt_succ_iff_le.mp hi)).resolve_right (fun eq => hk (eq ▸ hs))
          exact (ftruth jt).mp (ih k (lt_add_one _)) ((skip k hk).mp ht))
    exact (ftruth hj).mp (all n (lt_add_one _)) goal
  · intro rows
    let f := fun i => signedPrefix i z
    haveI : Language.DefinableFunction₁ ℒₒᵣ f := by unfold f; arith_def
    have all := definable_truth_trace ind f (n+1) (by
      intro i hi ih
      by_cases h : i = 0
      · simpa [f,h,signedPrefix_zero] using top
      · obtain ⟨k,rfl⟩ := (zero_or_succ i).resolve_left h
        by_cases hk : Sent k
        · exact (step k hk).mpr ⟨ih k (lt_add_one _), rows k (lt_of_add_lt_add_right hi) hk⟩
        · exact (skip k hk).mpr (ih k (lt_add_one _)))
    exact all n (lt_add_one _)

theorem truth_signedPrefix_bits {U : V → Prop} (cl : Clauses U) (ind : ThetaInduction U) (p z : V) :
    U (signedPrefix p z) ↔ ∀ i < p, Sent i →
      (U i ↔ (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 1) := by
  rw [truth_signedPrefix cl ind]
  refine forall_congr' (fun i => ?_)
  refine imp_congr_right (fun _ => imp_congr_right (fun hs => ?_))
  rw [literal_eval]
  by_cases h : (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 1
  · simp [h]
  · rw [if_neg h,cl.neg _ hs]
    simp [h]

def CanonicalSignTable (p z : V) : Prop :=
   z < Exp.exp p ∧
    ∀ i < p, ¬ Sent i → (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 0

theorem signedPrefix_selects {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (p z : V) :
    CanonicalSignTable p z ∧ U (signedPrefix p z) ↔
      z < Exp.exp p ∧ ∀ i < p,
        (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ = 1 ↔ Sent i ∧ U i := by
  rw [truth_signedPrefix_bits cl θ]
  constructor
  · rintro ⟨⟨hb,zeroes⟩,signs⟩
    refine ⟨hb,fun i hi => ?_⟩
    by_cases h : Sent i
    · simpa only [h,true_and] using (signs i hi h).symm
    · simp only [h,false_and,zeroes i hi h,zero_ne_one]
  · rintro ⟨hb,h⟩
    refine ⟨⟨hb,fun i hi no => ?_⟩,fun i hi hs => ?_⟩
    · exact (history_bit_eq_zero_iff_not_mem z i).mpr
        (fun hm => no (((h i hi).mp ((history_bit_iff_mem z i).mpr hm)).1))
    · simpa only [hs,true_and] using (h i hi).symm

/-- Unique source-true canonical branch for the actual increasing-index
literal prefix conjunction. No assumption of typing is used. -/
theorem unique_true_signedPrefix {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U)
    (ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB) (p : V) :
    ∃! z, CanonicalSignTable p z ∧ U (signedPrefix p z) := by
  obtain ⟨z,hz,h⟩ := canonical_source_prefix_exact ind p
  exact ⟨z,(signedPrefix_selects cl θ p z).mpr hz,
    fun y hy => h y ((signedPrefix_selects cl θ p y).mp hy)⟩

end PropSnd.NumeralRule.PositiveHistory
