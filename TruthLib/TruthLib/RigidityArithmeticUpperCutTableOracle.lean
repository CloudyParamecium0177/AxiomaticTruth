import TruthLib.RigidityArithmeticUpperCutTableSecond
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
set_option maxHeartbeats 850000
set_option maxRecDepth 1500

/-- The bounded syntax test computes the two arguments of the literal old bound. -/
noncomputable def secondBound : ArithmeticSemisentence 1 :=
  “p. ∃ a < p, ∃ v w c t, !qqRelDef p 2 1 v ∧ !adjoinDef v t w ∧
    !adjoinDef w c 0 ∧ !qqFuncDef c 0 2 0 ∧ !numeralGraph t a”

theorem secondBound_iff (p : M) :
    (M ⊧/![p] secondBound) ↔ aboveOldAxiom p := by
  simp [secondBound,aboveOldAxiom,aboveOld,cutoffTerm]
  tauto

noncomputable def cutQuoteNumeral (k : ℕ) : ArithmeticSemisentence 1 := “p. p = ↑k”

noncomputable def cutQuoteList : List (Sentence L) → ArithmeticSemisentence 1
  | [] => ⊥
  | φ :: xs => cutQuoteNumeral (Encodable.encode φ) ⋎ cutQuoteList xs

theorem cutQuoteList_exact (xs : List (Sentence L)) (p : M) :
    (cutQuoteList xs).Eval ![p] Empty.elim ↔ ∃ φ ∈ xs, p = (⌜φ⌝ : M) := by
  induction xs with
  | nil => simp [cutQuoteList]
  | cons φ xs ih =>
    simp [cutQuoteList,cutQuoteNumeral,ih,Sentence.quote_eq_encode,numeral_eq_natCast]

theorem elementaryLeaf_sentence {p : M} (hp : elementaryLeaf p) : (ℒₒᵣ).IsSentence p := by
  obtain ⟨n,φ,v,_,rfl⟩ := hp
  have h := subst_no_free_names (⌜φ⌝ : Semiformula M ℒₒᵣ n)
    (Language.IsSemisentence.quote (V:=M) φ)
    (fun i => (𝕹 (v i) : Term M ℒₒᵣ)) (by
      intro i
      ext
      change termShift ℒₒᵣ (numeral (v i)) = numeral (v i)
      exact numeral_shift (v i))
  simpa only [Nat.cast_zero] using h

variable {K : Language}
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (oracle : Semisentence K 1)
variable (T : ArithmeticTheory) [T.Δ₁]

/-- Retain the first oracle only on arithmetic sentences. In particular, the
old interpretations of the two extra symbols do not propagate. -/
noncomputable def secondOracle : Semisentence K 1 :=
  (FirstOrder.Semiformula.lMap ι (Arithmetic.Bootstrapping.isSentence ℒₒᵣ).sigma.val ⋏ oracle) ⋎
    (FirstOrder.Semiformula.lMap ι (cutQuoteList (cutoffGR T :: cutoffCSLeafCodes)) ⋎
      FirstOrder.Semiformula.lMap ι secondBound)

variable [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))

include hι in
omit [K.ORing] [Tarski.Structure.ORing K M] in
theorem secondOracle_iff (p : M) :
    (secondOracle ι oracle T).Evalb ![p] ↔
      ((ℒₒᵣ).IsSentence p ∧ oracle.Evalb ![p]) ∨
      (cutoffGRAxiom T p ∨ cutoffCSLeafAxiom p) ∨ aboveOldAxiom p := by
  simp [secondOracle,FirstOrder.Semiformula.Evalb,eval_lift ι hι,
    secondBound_iff,cutQuoteList_exact,cutoffCSLeafAxiom,cutoffGRAxiom]

include hι in
omit [K.ORing] [Tarski.Structure.ORing K M] in
theorem secondOracle_sentence (p : M) (h : (secondOracle ι oracle T).Evalb ![p]) : L.IsSentence p := by
  rcases (secondOracle_iff ι oracle T hι p).mp h with h | (h|h) | h
  · exact old_sentence h.1
  · exact cutoffGRAxiom_sentential T h
  · exact cutoffCSLeafAxiom_sentence h
  · obtain ⟨b,rfl⟩ := (aboveOldAxiom_iff p).mp h
    exact aboveOld_sentence b

include hι in
omit [K.ORing] [Tarski.Structure.ORing K M] in
theorem secondOracle_diagram (hd : ArithmeticDiagramAccepted (M:=M) oracle) :
    ArithmeticDiagramAccepted (M:=M) (secondOracle ι oracle T) := by
  intro n φ v h
  exact (secondOracle_iff ι oracle T hι _).mpr
    (Or.inl ⟨elementaryLeaf_sentence ⟨n,φ,v,h,rfl⟩,hd n φ v h⟩)

include hι in
omit [K.ORing] [Tarski.Structure.ORing K M] in
theorem secondOracle_contains (hd : ArithmeticDiagramAccepted (M:=M) oracle)
    {scope : M → Prop} {S : M → M → Prop}
    (old : ∀ p, oldDiagram (L := ℒₒᵣ) scope S p → oracle.Evalb ![p])
    {p : M} (h : prolongationAxiom scope S elementaryLeaf
      (fun q => cutoffCSLeafAxiom q ∨ cutoffGRAxiom T q) p) :
    (secondOracle ι oracle T).Evalb ![p] := by
  apply (secondOracle_iff ι oracle T hι p).mpr
  rcases h with h | ⟨_,h|h|h⟩ | h
  · exact Or.inl ⟨h.1,old p h⟩
  · refine Or.inl ⟨elementaryLeaf_sentence h,?_⟩
    obtain ⟨n,φ,v,hv,rfl⟩ := h
    exact hd _ φ v hv
  · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inr h)

include hι ind in
theorem secondOracle_locallyCoded :
    LocallyCoded (fun p : M => (secondOracle ι oracle T).Evalb ![p]) := by
  let lt : Semisentence K 2 := FirstOrder.Semiformula.lMap ι “x y. x < y”
  let bit : Semisentence K 2 := FirstOrder.Semiformula.lMap ι “x y. x ∈ y”
  apply locallyCoded_of_inductionScheme (secondOracle ι oracle T) lt bit (fun _ => Iff.rfl) ?_ ?_ ind
  · intro i j
    simp [lt,eval_lift ι hι,FirstOrder.Semiformula.Evalb]
  · intro i j
    simp [bit,eval_lift ι hι,FirstOrder.Semiformula.Evalb]

end TruthLib.RigidityArithmeticUpper.CutLanguage
