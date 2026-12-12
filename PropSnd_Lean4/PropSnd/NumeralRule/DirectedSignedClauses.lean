import PropSnd.NumeralRule.DirectedSignedUnion
import PropSnd.NumeralRule.WitnessVectorConflict
import PropSnd.NumeralRule.WitnessVectorBooleanProjection
import PropSnd.NumeralRule.NamedWitnessExistential
import PropSnd.NumeralRule.NativeTermComputation
import PropSnd.NumeralRule.NativeUniversalElimPR

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.NumeralRule.NativeLiteralConsistencyImp PropSnd.NumeralRule.NativeAbstraction
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
variable {I : Type*} (K : I → V)

open private all_matrix_only from PropSnd.NumeralRule.WitnessVectorDeduction
open private encode_all from PropSnd.NumeralRule.NativeFixedFormulaQuote

private theorem entry_base {k p : V} : hasEntry k p → VBase k p := by
  rintro ⟨i,hi,he⟩
  exact vector_base_listed hi he

theorem vector_base_all_num {k x p a : V} :
    VBase k (allQ x p) → VBase k (replace x (num a) p) := by
  rw [vector_base_iff,vector_base_iff,encode_all]
  let m := abstractFree 0 x (encodeFormula p)
  have hm : IsSemiformula ℒₒᵣ 1 m := by
    simpa [m] using abstractFree_arity x (encode_signed p).1
  have ht : IsTerm ℒₒᵣ (PropSnd.Definability.successorNumeral a) := by
    rw [←encode_numeral]
    exact encodeTerm_arity (0:V) (num a)
  rintro ⟨d,hd⟩
  exact ⟨_,FinitePAProof.universalElimCode_ok hm ht
    (instantiate_encodeFormula x a p).symm hd⟩

/-- Compositional clauses from actual directed, complete, consistent
premise vectors, and literal existential witnesses. -/
theorem signedUnion_clauses [Nonempty I] {out : V}
    (hl : ∀ i j, j < len (K i) → Sent (nth (K i) j))
    (hdir : DirectedEntries K) (hout : Sent out)
    (hCons : ∀ i, ¬ Level VBase 0 (K i) out)
    (hDec : ∀ q, Sent q → signedUnion K q ∨ signedUnion K (neg q))
    (hWitness : ∀ x p, signedUnion K (exQ x p) →
      ∃ a, signedUnion K (replace x (num a) p)) : Clauses (signedUnion K) := by
  classical
  let i₀ : I := Classical.choice inferInstance
  have lift {p : V} (h : Sent p) {i : I} : VBase (K i) p → signedUnion K p :=
    signedUnion_ordinary K hl hdir hout hCons hDec h
  have negLaw (p : V) (hp : Sent p) : signedUnion K (neg p) ↔ ¬ signedUnion K p := by
    constructor
    · rintro ⟨j,hj⟩ ⟨i,hi⟩
      obtain ⟨l,h⟩ := hdir i j
      exact hCons l ⟨hout,vector_base_of_complementary_entries (h p (Or.inl hi)) (h (neg p) (Or.inr hj))⟩
    · intro h
      exact (hDec p hp).resolve_left h
  have hAtom (z w : V) (hz : ClosedTerm z) (hw : ClosedTerm w) :
      signedUnion K (eqn z w) ↔ value z = value w := by
    have hs : Sent (eqn z w) := by intro x r; simp [hz x r,hw x r]
    constructor
    · intro h
      by_contra hn
      have hPr : VBase (K i₀) (neg (eqn z w)) :=
        vector_of_native_PA (NativeTermComputation.named_atomic_false hz hw hn)
      exact (negLaw _ hs).mp (lift (sentNeg _ hs) hPr) h
    · intro h
      have hPr : VBase (K i₀) (eqn z w) :=
        vector_of_native_PA (NativeTermComputation.named_atomic_true hz hw h)
      exact lift hs hPr
  have hAnd (p q : V) (hp : Sent p) (hq : Sent q) :
      signedUnion K (Code.and p q) ↔ signedUnion K p ∧ signedUnion K q := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨lift hp (by simpa using vector_base_and_projection true (entry_base hi)),
        lift hq (by simpa using vector_base_and_projection false (entry_base hi))⟩
    · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
      obtain ⟨l,h⟩ := hdir i j
      exact lift (sentAnd _ _ hp hq) (vector_base_and
        (entry_base (h p (Or.inl hi))) (entry_base (h q (Or.inr hj))))
  refine ⟨⟨hAtom,negLaw,hAnd⟩,?_⟩
  intro x p hp
  constructor
  · rintro ⟨i,hi⟩ a
    exact lift (sentInstance hp a) (vector_base_all_num (entry_base hi))
  · intro h
    by_contra noAll
    obtain ⟨i,hi⟩ := (negLaw _ hp).mpr noAll
    have hx := sent_ex (only_neg (all_matrix_only hp))
    have hP : VBase (K i) (exQ x (neg p)) := by
      have hN := entry_base hi
      rw [vector_base_iff] at hN ⊢
      simpa only [encode_negAll_witnessEx] using hN
    obtain ⟨a,ha⟩ := hWitness x (neg p) (lift hx hP)
    have ha' : signedUnion K (neg (replace x (num a) p)) := by simpa using ha
    exact (negLaw _ (sentInstance hp a)).mp ha' (h a)

end PropSnd.NumeralRule.WitnessTable
