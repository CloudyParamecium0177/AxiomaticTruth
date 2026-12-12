import TruthLib.RigidityArithmeticUpperInternalPrefix

/-! Native polarity duality for arbitrarily long internal prenex words. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private def flipBlueprint : VecRec.Blueprint 0 where
  nil := .mkSigma “y. y = 0”
  adjoin := .mkSigma “y b s ih.
    (b = 0 ∧ !adjoinDef y 1 ih) ∨ (b ≠ 0 ∧ !adjoinDef y 0 ih)”

noncomputable def flipBit (b : M) : M := if b=0 then 1 else 0

instance flipBit.definable : 𝚺ᴬ₁-Function₁ (flipBit : M → M) := by
  let F : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “y z. (z = 0 ∧ y = 1) ∨ (z ≠ 0 ∧ y = 0)”
  apply (show 𝚺ᴬ₁-Function₁ (flipBit : M → M) via F from .mk fun v => ?_).to_definable
  by_cases h : v 1 = 0 <;> simp [F,flipBit,h]

private noncomputable def flipConstruction : VecRec.Construction M flipBlueprint where
  nil _ := 0
  adjoin _ b _ ih := flipBit b ∷ ih
  nil_defined := .mk fun v => by simp [flipBlueprint]
  adjoin_defined := .mk fun v => by
    simp [flipBlueprint,flipBit]
    by_cases h : v 1 = 0 <;> simp [h]

noncomputable def flip (v : M) : M := flipConstruction.result ![] v

instance flip.definable : 𝚺ᴬ₁-Function₁ (flip : M → M) :=
  (show 𝚺ᴬ₁-Function₁ (flip : M → M) via flipBlueprint.resultDef from
    flipConstruction.result_defined).to_definable

@[simp] theorem flip_nil : flip (0:M) = 0 := by simp [flip,flipConstruction]
@[simp] theorem flip_adjoin (b v : M) : flip (b ∷ v) = flipBit b ∷ flip v := by
  simp [flip,flipConstruction]

theorem flip_len (v : M) : len (flip v) = len v := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · definability
  · simp
  · simp_all

theorem flip_nth {v i : M} (hi : i < len v) : (flip v).[i] = flipBit v.[i] := by
  suffices ∀ v i : M, i < len v → (flip v).[i] = flipBit v.[i] from this v i hi
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro b v ih i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp
    · simpa using ih j (by simpa using hi)

theorem flip_bits (v : M) : Bits (flip v) := by
  intro i hi
  rw [flip_len] at hi
  rw [flip_nth hi]
  by_cases h : v.[i]=0 <;> simp [flipBit,h]

private theorem flipBit_eq {b c : M} (hb : b=0 ∨ b=1) (hc : c=0 ∨ c=1) :
    flipBit b = flipBit c ↔ b=c := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [flipBit]

theorem flip_blocks (v : M) (hv : Bits v) : blocks (flip v) = blocks v := by
  suffices ∀ v : M, Bits v → blocks (flip v) = blocks v from this v hv
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro b v ih h
    obtain ⟨hb,hv⟩ := (bits_adjoin b v).mp h
    rw [flip_adjoin,blocks_adjoin,blocks_adjoin,ih hv]
    by_cases he : v = 0
    · simp [he]
    · have hl : 0 < len v := pos_iff_ne_zero.mpr (not_congr len_zero_iff_eq_nil |>.mpr he)
      have hf : flip v ≠ 0 := by
        intro hz
        exact he (len_zero_iff_eq_nil.mp (by simpa [hz] using (flip_len v).symm))
      simp [he,hf,flip_nth hl,flipBit_eq hb (hv 0 hl)]

theorem flip_wrap_is_neg {v p n : M} (hp : IsSemiformula ℒₒᵣ (n+len v) p) :
    wrap (flip v) (neg ℒₒᵣ p) = neg ℒₒᵣ (wrap v p) := by
  suffices ∀ (v n : M), IsSemiformula ℒₒᵣ (n+len v) p →
      wrap (flip v) (neg ℒₒᵣ p) = neg ℒₒᵣ (wrap v p) from this v n hp
  apply adjoin_ISigma1.pi1_succ_induction
  · definability
  · simp
  · intro b v ih n h
    have hn : n+len (b ∷ v) = (n+1)+len v := by simp; ac_rfl
    rw [hn] at h
    have hw := (wrap_semiformula v p (n+1)).mpr h
    by_cases hb : b=0 <;> simp [flipBit,hb,hw.isUFormula,ih (n+1) h]

/-- The dual alternation count needs at most a virtual leading universal;
the same bound is read as a Σ count on the literal polarity dual. -/
noncomputable def piRank (v : M) : M :=
  if v=0 ∨ v.[0]=1 then blocks v else blocks v+1

theorem sigmaRank_flip {v : M} (hv : Bits v) : sigmaRank (flip v) = piRank v := by
  by_cases he : v = 0
  · simp [he,sigmaRank,piRank]
  · have hl : 0 < len v := pos_iff_ne_zero.mpr (not_congr len_zero_iff_eq_nil |>.mpr he)
    have hf : flip v ≠ 0 := by
      intro hz
      exact he (len_zero_iff_eq_nil.mp (by simpa [hz] using (flip_len v).symm))
    rcases hv 0 hl with h | h <;>
      simp [sigmaRank,piRank,he,hf,flip_nth hl,h,flipBit,flip_blocks v hv]

/-- Cutoff-correct literal negation from the Π-side to the Σ-side,
without counting every quantifier as a fresh block. -/
theorem neg_below_of_piRank {v p n c : M} (hv : Bits v)
    (hp : IsSemiformula ℒₒᵣ (n+len v) p) (hb : IsBounded p) (hr : piRank v ≤ c) :
    PrenexBelow c n (neg ℒₒᵣ (wrap v p)) :=
  ⟨flip v,neg ℒₒᵣ p,flip_bits v,IsBounded.neg hp.isUFormula hb,
    by simpa only [flip_len] using hp.neg,flip_wrap_is_neg hp,
    by simpa only [sigmaRank_flip hv] using hr⟩


def flipGraph : 𝚺ᴬ₁.Semisentence 2 := flipBlueprint.resultDef

theorem flipGraph_iff (z v : M) : flipGraph.val.Eval ![z,v] Empty.elim ↔ z = flip v :=
  (flipConstruction (M := M)).eval_resultDef ![z,v]

end TruthLib.RigidityArithmeticUpper.InternalPrefix
