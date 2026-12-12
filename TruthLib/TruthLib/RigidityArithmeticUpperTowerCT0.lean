import TruthLib.PAStandardDisquotation
import TruthLib.RigidityArithmeticUpperTowerInduction
import TruthLib.RigidityArithmeticUpperTowerRegular

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open TruthLib.PAStandardDisquotation

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The actual object-language closure criterion, entry by entry,
including free names. The internal length is not a standard parameter. -/
def ClosedList (e : M) : Prop := ∀ j < len e, (ℒₒᵣ).IsClosedSemiterm 0 e.[j]

theorem ClosedList.vector {e : M} (he : ClosedList e) :
    ClosedTerms e ∧ termShiftVec ℒₒᵣ (len e) e = e := by
  have h : ClosedTerms e := IsSemitermVec.iff.mpr ⟨rfl,fun j hj => (he j hj).isSemiterm⟩
  refine ⟨h,?_⟩
  apply nth_ext' (len e) (by simp [h.isUTerm]) rfl
  intro j hj
  rw [nth_termShiftVec h.isUTerm hj,(he j hj).termShift_eq]

/-- Native Foundation numeral compositionality, negation, domain,
full simultaneous REG and the portable syntactic bounded-induction scheme.
No global reflection axiom occurs in this record. -/
structure NativeCT0 (T : M → Prop) : Prop where
  typed : ∀ {p}, T p → (ℒₒᵣ).IsSentence p
  clauses : LocalClauses T
  negate : ∀ {p}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p)
  regular : ∀ {p e w}, ClosedList e → ClosedList w → (ℒₒᵣ).IsSemisentence (len e) p →
      len w = len e → (∀ i < len e, termVal 0 e.[i] = termVal 0 w.[i]) →
      (T (subst ℒₒᵣ e p) ↔ T (subst ℒₒᵣ w p))
  induction : ATPortableBounded.PredBoundedInduction T

namespace Fragments
variable {C : Stages} (F : Fragments C) (hc : ∀ i, ClosesTerms (F.S i))

theorem truth_bounded {p : C.Limit} (hp : (ℒₒᵣ).IsSentence p) (hb : IsBounded p) :
    F.TrueSentence p ↔ BoundedSatisfied 0 p :=
  F.sat_bounded (e:=0) (by simpa using hp) hb

include hc in
theorem local_clauses : LocalClauses F.TrueSentence := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,F.truth_forall hc,F.truth_exists hc⟩
  · exact (F.truth_bounded (by simp) (by simp)).mpr (BoundedSatisfied.verum 0)
  · exact fun h => BoundedSatisfied.falsum 0 ((F.truth_bounded (by simp) (by simp)).mp h)
  · intro t u ht hu
    have h : (ℒₒᵣ).IsSentence (qqEQ t u) := by
      apply Language.IsSemisentence.of_shift_eq
      · simp [qqEQ,ht.isSemiterm,hu.isSemiterm]
      · simp [qqEQ,ht.isSemiterm.isUTerm,hu.isSemiterm.isUTerm,termShiftVec_cons₂,
          ht.termShift_eq,hu.termShift_eq]
    exact (F.truth_bounded h (by simp [qqEQ])).trans <|
      BoundedSatisfied.eq_iff ht.isSemiterm.isUTerm hu.isSemiterm.isUTerm
  · intro t u ht hu
    have h : (ℒₒᵣ).IsSentence (qqNEQ t u) := by
      apply Language.IsSemisentence.of_shift_eq
      · simp [qqNEQ,ht.isSemiterm,hu.isSemiterm]
      · simp [qqNEQ,ht.isSemiterm.isUTerm,hu.isSemiterm.isUTerm,termShiftVec_cons₂,
          ht.termShift_eq,hu.termShift_eq]
    exact (F.truth_bounded h (by simp [qqNEQ])).trans <|
      BoundedSatisfied.neq_iff ht.isSemiterm.isUTerm hu.isSemiterm.isUTerm
  · intro t u ht hu
    have h : (ℒₒᵣ).IsSentence (qqLT t u) := by
      apply Language.IsSemisentence.of_shift_eq
      · simp [qqLT,ht.isSemiterm,hu.isSemiterm]
      · simp [qqLT,ht.isSemiterm.isUTerm,hu.isSemiterm.isUTerm,termShiftVec_cons₂,
          ht.termShift_eq,hu.termShift_eq]
    exact (F.truth_bounded h (by simp [qqLT])).trans <|
      BoundedSatisfied.lt_iff ht.isSemiterm.isUTerm hu.isSemiterm.isUTerm
  · intro t u ht hu
    have h : (ℒₒᵣ).IsSentence (qqNLT t u) := by
      apply Language.IsSemisentence.of_shift_eq
      · simp [qqNLT,ht.isSemiterm,hu.isSemiterm]
      · simp [qqNLT,ht.isSemiterm.isUTerm,hu.isSemiterm.isUTerm,termShiftVec_cons₂,
          ht.termShift_eq,hu.termShift_eq]
    exact (F.truth_bounded h (by simp [qqNLT])).trans <|
      BoundedSatisfied.nlt_iff ht.isSemiterm.isUTerm hu.isSemiterm.isUTerm

  · intro p q hp hq
    exact F.sat_boolean (e:=0) (p:=p) (q:=q) true (by simpa using hp) (by simpa using hq)
  · intro p q hp hq
    exact F.sat_boolean (e:=0) (p:=p) (q:=q) false (by simpa using hp) (by simpa using hq)

include hc in
theorem native_ct0 : NativeCT0 F.TrueSentence where
  typed := F.truth_typed
  clauses := F.local_clauses hc
  negate := fun {p} hp => F.sat_neg (p:=p) (e:=0) (by simpa using hp)
  regular := fun he hw hp hlen hval =>
    F.regular hc he.vector.1 hw.vector.1 he.vector.2 hw.vector.2 hp hlen hval
  induction := F.bounded_induction

end Fragments

end TruthLib.RigidityArithmeticUpper.Tower
