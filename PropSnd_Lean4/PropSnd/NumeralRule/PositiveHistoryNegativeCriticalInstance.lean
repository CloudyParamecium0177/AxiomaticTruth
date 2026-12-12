import PropSnd.NumeralRule.PositiveHistoryNegativeRankRange
import PropSnd.NumeralRule.ParityNativeIncompatible
import PropSnd.NumeralRule.PositiveHistoryRankMonotonicity

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.NumeralRule.NativeNegativeQuery
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance negativeCriticalDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne

open private body body_instance eval_terminal numQuote from PropSnd.NumeralRule.Interpretation
open private cmp_and from PropSnd.NumeralRule.ParityNativeIncompatible
open private em_pair or_left or_right from PropSnd.NumeralRule.ParityNative
open private literalQuery_sent from PropSnd.NumeralRule.PositiveHistoryNegativeRankRange

/-- Actual NNF proof of either negative conjunction inclusion. -/
private theorem vector_base_neg_and (k a b : V) (takeLeft : Bool) :
    VBase k (imp (Code.neg (if takeLeft then a else b)) (Code.neg (Code.and a b))) := by
  have haf := (encode_signed a).2.1
  have hbf := (encode_signed b).2.1
  let p := if takeLeft then a else b
  let S := insert (encodeFormula p) (∅:V)
  have E : (𝗣𝗔 : ArithmeticTheory).Derivable (insert (encodeComplement p) S) :=
    (em_pair p).exchange
  have D : (𝗣𝗔 : ArithmeticTheory).Derivable (insert (qqOr (encodeComplement a) (encodeComplement b)) S) := by
    cases takeLeft
    · exact or_right haf E
    · exact or_left hbf E
  have H : (𝗣𝗔 : ArithmeticTheory).Derivable
      (insert (qqOr (encodeFormula p) (qqOr (encodeComplement a) (encodeComplement b))) (∅:V)) :=
    Theory.Derivable.or D.exchange
  have eq : encodeFormula (imp (Code.neg p) (Code.neg (Code.and a b))) =
      qqOr (encodeFormula p) (qqOr (encodeComplement a) (encodeComplement b)) := by
    rw [encode_imp]
    simp [encodeComplement,encodeFormula,formulaPair_neg,formulaPair_and]
  apply (vector_base_iff _ _).mpr
  change FinitePAProof.Provable _ (encodeFormula (imp (Code.neg p) (Code.neg (Code.and a b))))
  rw [eq]
  obtain ⟨d,hd⟩ := Theory.Derivable.toProvable H
  exact ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩

/-- Both ways of falsifying a literal critical row embed at successor
rank. Unlike the missing-range branch, the left branch still requires
the rank-one construction for the literal negation of the *vector* terminal
test. -/
theorem truth_rank_negative_critical_of_either {T : V → Prop} (cl : Clauses T)
    (i K w m : V) :
    let b := vectorNamedProvability
    let f := Internal.template b i K
    let term := qf 3 ![num K,num w,num m] (Internal.terminal b)
    let rq := literalQuery m f
    (T (Internal.atCode b (i+1) K (Code.neg term)) ∨
      T (Internal.atCode b (i+1) K (Code.neg rq))) →
    T (Internal.atCode b (i+1) K
      (replace 1 (num m) (Code.neg (body b K w (variableTerm 1) f)))) := by
  let b := vectorNamedProvability
  let f := Internal.template b i K
  let term := qf 3 ![num K,num w,num m] (Internal.terminal b)
  let rq := literalQuery m f
  have ht : Sent term := sent_qf 3 (fun j => by match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => exact num_closed _) _
  have hr : Sent rq := literalQuery_sent (Internal.only_template b K i)
  have hAll : Sent (Code.neg (Code.and term rq)) := sentNeg _ (sentAnd _ _ ht hr)
  change (_ ∨ _) → T (Internal.atCode b (i+1) K (replace 1 (num m)
    (Code.neg (body b K w (variableTerm 1) f))))
  rw [Code.sub_neg,body_instance b K w m f (Internal.only_template b K i)]
  change _ → T (Internal.atCode b (i+1) K (Code.neg (Code.and term rq)))
  intro H
  rcases H with hl | hrank
  · exact truth_rank_succ_postcompose cl K i _ _ (sentNeg _ ht) hAll
      (vector_base_neg_and K term rq true) hl
  · exact truth_rank_succ_postcompose cl K i _ _ (sentNeg _ hr) hAll
      (vector_base_neg_and K term rq false) hrank

theorem truth_rank_negative_critical_of_missing {T : V → Prop} (cl : Clauses T)
    (i K w m x : V) :
    let b := vectorNamedProvability
    let f := Internal.template b i K
    T (Internal.atCode b (i+1) K (Code.neg (Internal.atCode b i K (replace 0 (num x) m)))) →
    T (Internal.atCode b (i+1) K
      (replace 1 (num m) (Code.neg (body b K w (variableTerm 1) f)))) := by
  dsimp only
  intro h
  exact truth_rank_negative_critical_of_either cl i K w m
    (Or.inr (truth_rank_negative_range cl i K m x h))

/-- Before reabstracting the rejected-matrix rows, all literal numeral
instances at rank i+1 follow from the exact lower-rank negative lift and
the fixed terminal-test negative lift. This does not yet build an internal
rule matrix with free old name 0. -/
theorem truth_rank_all_negative_critical {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (i K w : V)
    (h : ¬T (Internal.atCode vectorNamedProvability (i+1) K w))
    (prior : ∀ u, Sent u → ¬T (Internal.atCode vectorNamedProvability i K u) →
      T (Internal.atCode vectorNamedProvability (i+1) K
        (Code.neg (Internal.atCode vectorNamedProvability i K u))))
    (terminalRankOne : ∀ m,
      let term := qf 3 ![num K,num w,num m] (Internal.terminal vectorNamedProvability)
      ¬T term → T (Internal.atCode vectorNamedProvability 1 K (Code.neg term))) :
    ∀ m, T (Internal.atCode vectorNamedProvability (i+1) K
      (replace 1 (num m) (Code.neg (body vectorNamedProvability K w (variableTerm 1)
        (Internal.template vectorNamedProvability i K))))) := by
  intro m
  let b := vectorNamedProvability
  let t := qf 3 ![num K,num w,num m] (Internal.terminal b)
  by_cases ht : T t
  · have ate : (fun j => num (![K,w,m] j)) = ![num K,num w,num m] := by
      funext j; match j with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
    have he := (numQuote cl ![K,w,m] (Internal.terminal b)).trans (eval_terminal b K w m)
    rw [ate] at he
    obtain ⟨hw,hm,hp⟩ := he.mp ht
    have hbad : ∃ x, ¬T (Internal.atCode b i K (replace 0 (num x) m)) := by
      by_contra! ha
      exact h ((Internal.truth_atCode_succ cl b i K w).mpr (Or.inr ⟨hw,m,hm,ha,hp⟩))
    obtain ⟨x,hx⟩ := hbad
    exact truth_rank_negative_critical_of_missing cl i K w m x (prior _ (sentInstance hm x) hx)
  · have tr := terminalRankOne m ht
    have hle : (1:V) ≤ i+1 := by simpa only [zero_add] using add_le_add_right (zero_le i) (1:V)
    exact truth_rank_negative_critical_of_either cl i K w m
      (Or.inl (Internal.truth_atCode_mono cl θ b K (Code.neg t) 1 (i+1) hle tr))

end PropSnd.NumeralRule.PositiveHistory
