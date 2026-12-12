import PropSnd.Witness.Regular
import PropSnd.Witness.Interpretation

/-!
# Round 6 (N7): object level — Theorem 1 complete, Corollary 3 first sentence with REG

Paper 3, Theorem 1 (`transfer`), all three assertions, and the first sentence of
Corollary 3, in the `¬,∧,∀` presentation of the project's codes (decision D1), over PA.

* `PBstar ω`: the parameter-free `L`-formula `P*_B(e) ≡ ∃y (y = h*(e) ∧ T(y))`, with `h*`
  given by the fixed graph of the program `hStarProg ω` (N7, `Witness.Regular`). In a model
  of `CT⁻_A` it defines `P*_B(e) = Sent(e) ∧ V*_{sk e}(N e)` (`predOf_PBstar_eq`).
* `CTminusWR ω = CT⁻_W + REG`, `CT0WR ω = CT_{0,W} + REG`, with REG the round-4 sentence
  `regSentence` (full simultaneous REG, internal lists of any length; the paper's wording
  is the same principle, `reg_iff_regFV`). The source theories `CTminusW ωA`, `CT0W ωA`
  contain no REG.
* `transfer_interpretation_reg`, `transfer_axioms_reg`: every theorem of `CT⁻_B + REG`, with
  `T` replaced by `P*_B`, is a theorem of `CT⁻_A`; in particular REG for `P*_B`
  (`transfer_reg`). `transfer_interpretation0_reg`, `transfer_induction_reg`: the same for
  `CT_{0,B} + REG` in `CT_{0,A}`, in particular every instance of `IΔ₀(P*_B)`.
* `theorem1_numTerm`: **Theorem 1** for `A, B ∈ {num, term}`: the unregularized definition
  `P_B` (round 5) and the regular definition `P*_B` both interpret `CT⁻_B` in `CT⁻_A` and
  inherit bounded induction; `P*_B` satisfies REG.
* `corollary_reg`: **Corollary 3, first sentence**, with regularity required of either,
  both or neither predicate: for `A, B ∈ {num, term}` and `rA, rB ∈ {false, true}`,
  `CT_{0,A}[+REG if rA]` and `CT_{0,B}[+REG if rB]` prove the same arithmetic sentences.
  `corollary_reg_old`: the same for the round-2 and round-3 axiomatizations `CT0`, `CT0term`
  (theorem-equivalent to `CT0W ωnum`, `CT0W ωterm`, round 5) with and without REG.

**Proof route.** As in round 5 (N6): completeness over `PAL` (`proveInPA`), the predicate
substitution `substT` with the translation lemma `models_substT`, and the model-level
result `transfer_model_reg`. Not covered: the second sentence of Corollary 3 (global
reflection, Gödel's second incompleteness theorem), the five-symbol presentation.
-/

namespace PropSnd.Witness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open Code

open private models_single PAL_sub_CTminus from PropSnd.Witness.Interpretation

/-! ### The regular definition as a formula -/

/-- `P*_B(e) ≡ ∃y (y = h*(e) ∧ T(y))`. A parameter-free `L`-formula. -/
def PBstar (ω : Semisentence ℒₒᵣ 1) : Semisentence L 1 :=
  “e. ∃ y, !(lift (hStarProg ω).graph.val) y e ∧ !tr y”

theorem predOf_PBstar {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (ω : Semisentence ℒₒᵣ 1) (X : V → Prop)
    (x : V) : predOf X (PBstar ω) x ↔ X (hStar ω x) := by
  unfold predOf PBstar
  simp [(Program.impl (V := V) (hStarProg ω)).spec.iff]
  rw [← eval_hStarProg ω x]

/-- In a model of `CT⁻_A`, `P*_B` defines the regular target of N7. -/
theorem predOf_PBstar_eq {ωA ωB : Semisentence ℒₒᵣ 1} {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    {T : V → Prop} (cl : WClauses (Wof ωA) T) : predOf T (PBstar ωB) = Pstar T ωB :=
  funext fun x => propext ((predOf_PBstar ωB T x).trans (Pstar_iff_hStar cl ωB x).symm)

/-! ### The theories with REG -/

/-- `CT⁻_W + REG`. -/
def CTminusWR (ω : Semisentence ℒₒᵣ 1) : Theory L := CTminusW ω + {regSentence}
/-- `CT_{0,W} + REG`. -/
def CT0WR (ω : Semisentence ℒₒᵣ 1) : Theory L := CT0W ω + {regSentence}

theorem PAL_sub_CTminusWR (ω : Semisentence ℒₒᵣ 1) : PAL ⊆ CTminusWR ω :=
  (PAL_sub_CTminusW ω).trans Set.subset_union_left
theorem PAL_sub_CT0WR (ω : Semisentence ℒₒᵣ 1) : PAL ⊆ CT0WR ω :=
  (PAL_sub_CT0W ω).trans Set.subset_union_left

section models
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

theorem models_CTminusWR (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧* CTminusWR ω ↔ (WClauses (Wof ω) T ∧ Typing T) ∧ Simul.Reg T := by
  rw [← models_CTminusW, ← models_regSentence]
  letI expV := expanded T
  change V ⊧ₘ* CTminusW ω + {regSentence} ↔ V ⊧ₘ* CTminusW ω ∧ V ⊧ₘ regSentence
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ModelsTheory.add_iff.mp h
    exact ⟨h1, modelsTheory_iff.mp h2 (Set.mem_singleton _)⟩
  · rintro ⟨h1, h2⟩
    exact ModelsTheory.add_iff.mpr ⟨h1, models_single (M := V) h2⟩

theorem models_CT0WR (ω : Semisentence ℒₒᵣ 1) :
    (expanded T).toStruc ⊧* CT0WR ω ↔ ((WClauses (Wof ω) T ∧ Typing T) ∧ IDelta0 T) ∧ Simul.Reg T := by
  rw [← models_CT0W, ← models_regSentence]
  letI expV := expanded T
  change V ⊧ₘ* CT0W ω + {regSentence} ↔ V ⊧ₘ* CT0W ω ∧ V ⊧ₘ regSentence
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ModelsTheory.add_iff.mp h
    exact ⟨h1, modelsTheory_iff.mp h2 (Set.mem_singleton _)⟩
  · rintro ⟨h1, h2⟩
    exact ModelsTheory.add_iff.mpr ⟨h1, models_single (M := V) h2⟩

end models

/-! ### Theorem 1, regular definition -/

section theorem1
variable {ωA ωB : Semisentence ℒₒᵣ 1} (hA : WitnessClassAx ωA) (hB : 𝗣𝗔 ⊢ closedAx ωB)
include hA hB

/-- **Paper 3, Theorem 1, first and second assertions (regular definition).** For every
theorem `φ` of `CT⁻_B + REG`, `CT⁻_A ⊢ φ[P*_B/T]`. The source theory has no REG. -/
theorem transfer_interpretation_reg (φ : Sentence L) (h : CTminusWR ωB ⊢ φ) :
    CTminusW ωA ⊢ substT (PBstar ωB) φ := by
  apply proveInPA (PAL_sub_CTminusW ωA)
  intro W _ _ T hm
  obtain ⟨cl, _⟩ := (models_CTminusW ωA).mp hm
  -- The clauses, typing and REG of `P*_B` alone (no induction component is invoked).
  have cl' := Pstar_wclauses (witnessClass_of_ax hA) cl ωB (closed_of_ax hB)
  rw [models_substT, predOf_PBstar_eq cl]
  have hm' : (expanded (Pstar T ωB)).toStruc ⊧* CTminusWR ωB :=
    (models_CTminusWR ωB).mpr ⟨⟨cl', Pstar_typing T ωB⟩, Pstar_reg T ωB⟩
  letI := expanded (Pstar T ωB)
  exact models_of_provable (M := W) hm' h

/-- `CT⁻_A` proves every axiom of `CT⁻_B + REG` with `T` replaced by `P*_B`. -/
theorem transfer_axioms_reg : ∀ φ ∈ CTminusWR ωB, CTminusW ωA ⊢ substT (PBstar ωB) φ :=
  fun φ hφ => transfer_interpretation_reg hA hB φ (Entailment.by_axm _ hφ)

/-- **`REG(P*_B)`** is a theorem of `CT⁻_A`. -/
theorem transfer_reg : CTminusW ωA ⊢ substT (PBstar ωB) regSentence :=
  transfer_axioms_reg hA hB _ (Or.inr (Set.mem_singleton _))

/-- The same interpretation of `CT_{0,B} + REG` in `CT_{0,A}`. -/
theorem transfer_interpretation0_reg (φ : Sentence L) (h : CT0WR ωB ⊢ φ) :
    CT0W ωA ⊢ substT (PBstar ωB) φ := by
  apply proveInPA (PAL_sub_CT0W ωA)
  intro W _ _ T hm
  obtain ⟨⟨cl, _⟩, ind⟩ := (models_CT0W ωA).mp hm
  obtain ⟨cl', typ', reg', ind'⟩ := transfer_model_reg (witnessClass_of_ax hA) cl ωB (closed_of_ax hB)
  rw [models_substT, predOf_PBstar_eq cl]
  have hm' : (expanded (Pstar T ωB)).toStruc ⊧* CT0WR ωB :=
    (models_CT0WR ωB).mpr ⟨⟨⟨cl', typ'⟩, ind' ind⟩, reg'⟩
  letI := expanded (Pstar T ωB)
  exact models_of_provable (M := W) hm' h

/-- **Paper 3, Theorem 1, third assertion (regular definition).** `CT_{0,A}` proves every
instance of `IΔ₀(P*_B)`. -/
theorem transfer_induction_reg : ∀ φ ∈ inductionRaw, CT0W ωA ⊢ substT (PBstar ωB) φ :=
  fun φ hφ => transfer_interpretation0_reg hA hB φ (Entailment.by_axm _ (Or.inl (Or.inr hφ)))

/-- Every arithmetic consequence of `CT_{0,B} + REG` is one of `CT_{0,A}`. -/
theorem arith_conseq_reg (σ : Sentence ℒₒᵣ) (h : CT0WR ωB ⊢ lift σ) : CT0W ωA ⊢ lift σ := by
  apply proveInPA (PAL_sub_CT0W ωA)
  intro W _ _ T hm
  obtain ⟨⟨cl, _⟩, ind⟩ := (models_CT0W ωA).mp hm
  obtain ⟨cl', typ', reg', ind'⟩ := transfer_model_reg (witnessClass_of_ax hA) cl ωB (closed_of_ax hB)
  have hm' : (expanded (Pstar T ωB)).toStruc ⊧* CT0WR ωB :=
    (models_CT0WR ωB).mpr ⟨⟨⟨cl', typ'⟩, ind' ind⟩, reg'⟩
  have hσ : (expanded (Pstar T ωB)).toStruc ⊧ lift σ := by
    letI := expanded (Pstar T ωB)
    exact models_of_provable (M := W) hm' h
  rw [models_lift] at hσ ⊢
  exact hσ

end theorem1

/-- Adding REG does not lose theorems. -/
theorem CT0W_le_CT0WR (ω : Semisentence ℒₒᵣ 1) (φ : Sentence L) (h : CT0W ω ⊢ φ) : CT0WR ω ⊢ φ := by
  apply proveInPA (PAL_sub_CT0WR ω)
  intro W _ _ T hm
  have hm' : (expanded T).toStruc ⊧* CT0W ω := (models_CT0W ω).mpr ((models_CT0WR ω).mp hm).1
  letI := expanded T
  exact models_of_provable (M := W) hm' h

/-! ### Theorem 1 and Corollary 3 for the classes of paper 3 -/

/-- **Paper 3, Theorem 1, for `A, B ∈ {num, term}`, all three assertions.**
1. The unregularized definition `P_B` (round 5): `CT⁻_A` proves the axioms of `CT⁻_B` with
   `T` replaced by `P_B`.
2. The regular definition `P*_B`: `CT⁻_A` proves the axioms of `CT⁻_B` and REG with `T`
   replaced by `P*_B`.
3. Both definitions inherit bounded induction: `CT_{0,A}` proves every instance of
   `IΔ₀(P_B)` and of `IΔ₀(P*_B)`.
Neither source theory contains REG. -/
theorem theorem1_numTerm {ωA ωB : Semisentence ℒₒᵣ 1} (hA : ωA ∈ numTerm) (hB : ωB ∈ numTerm) :
    (∀ φ ∈ CTminusW ωB, CTminusW ωA ⊢ substT (PB ωB) φ) ∧
    (∀ φ ∈ CTminusWR ωB, CTminusW ωA ⊢ substT (PBstar ωB) φ) ∧
    (∀ φ ∈ inductionRaw, CT0W ωA ⊢ substT (PB ωB) φ) ∧
    (∀ φ ∈ inductionRaw, CT0W ωA ⊢ substT (PBstar ωB) φ) :=
  ⟨(transfer_numTerm hA hB).1,
    transfer_axioms_reg (witnessClassAx_of_numTerm hA) (witnessClassAx_of_numTerm hB).1,
    (transfer_numTerm hA hB).2,
    transfer_induction_reg (witnessClassAx_of_numTerm hA) (witnessClassAx_of_numTerm hB).1⟩

/-- `CT_{0,W}`, with REG added when `r = true`. -/
def CT0Wr (ω : Semisentence ℒₒᵣ 1) (r : Bool) : Theory L := if r then CT0WR ω else CT0W ω

/-- Every version proves the same arithmetic sentences as `CT_{0,A}` without REG. -/
theorem CT0Wr_iff_CT0W {ω : Semisentence ℒₒᵣ 1} (h : ω ∈ numTerm) (r : Bool) (σ : Sentence ℒₒᵣ) :
    CT0Wr ω r ⊢ lift σ ↔ CT0W ω ⊢ lift σ := by
  cases r
  · exact Iff.rfl
  · exact ⟨arith_conseq_reg (witnessClassAx_of_numTerm h) (witnessClassAx_of_numTerm h).1 σ,
      CT0W_le_CT0WR ω (lift σ)⟩

/-- **Paper 3, Corollary 3, first sentence.** The closed-term and numeral versions of `CT₀`
have the same arithmetic consequences, also when regularity is required of either or both
predicates: for `A, B ∈ {num, term}` and `rA, rB ∈ {false, true}`. -/
theorem corollary_reg {ωA ωB : Semisentence ℒₒᵣ 1} (hA : ωA ∈ numTerm) (hB : ωB ∈ numTerm)
    (rA rB : Bool) (σ : Sentence ℒₒᵣ) : CT0Wr ωA rA ⊢ lift σ ↔ CT0Wr ωB rB ⊢ lift σ := by
  rw [CT0Wr_iff_CT0W hA, CT0Wr_iff_CT0W hB]
  exact witness_classes (witnessClassAx_of_numTerm hA) (witnessClassAx_of_numTerm hB) σ

private theorem models_add_reg {V : Type} [ORingStructure V] {T : V → Prop} {Th Th' : Theory L}
    (h : (expanded T).toStruc ⊧* Th ↔ (expanded T).toStruc ⊧* Th') :
    (expanded T).toStruc ⊧* (Th + {regSentence}) ↔ (expanded T).toStruc ⊧* (Th' + {regSentence}) := by
  letI expV := expanded T
  change V ⊧ₘ* (Th + {regSentence}) ↔ V ⊧ₘ* (Th' + {regSentence})
  rw [ModelsTheory.add_iff, ModelsTheory.add_iff]
  exact and_congr_left' h

/-- `CT_{0,num} + REG` proves the same sentences as `CT0 + REG` (round 2 axiomatization). -/
theorem CT0WR_num_iff (φ : Sentence L) : CT0WR ωnum ⊢ φ ↔ CT0 + {regSentence} ⊢ φ :=
  provable_iff_of_models (PAL_sub_CT0WR _)
    ((PAL_sub_CTminus.trans Set.subset_union_left).trans Set.subset_union_left)
    (fun _ _ _ _ => models_add_reg (models_add_inductionRaw models_CTminusW_num)) φ

/-- `CT_{0,term} + REG` proves the same sentences as `CT0term + REG` (round 3). -/
theorem CT0WR_term_iff (φ : Sentence L) : CT0WR ωterm ⊢ φ ↔ CT0term + {regSentence} ⊢ φ :=
  provable_iff_of_models (PAL_sub_CT0WR _)
    ((PAL_sub_CTtermMinus.trans CTtermMinus_sub_0).trans Set.subset_union_left)
    (fun _ _ _ _ => models_add_reg (models_add_inductionRaw models_CTminusW_term)) φ

/-- The same for the axiomatizations `CT0` (round 2) and `CT0term` (round 3): with or without
REG on either side, they prove the same arithmetic sentences. -/
theorem corollary_reg_old (rA rB : Bool) (σ : Sentence ℒₒᵣ) :
    ((if rA then CT0 + {regSentence} else CT0) ⊢ lift σ) ↔
      ((if rB then CT0term + {regSentence} else CT0term) ⊢ lift σ) := by
  have num : ∀ r : Bool, ((if r then CT0 + {regSentence} else CT0) ⊢ lift σ) ↔ CT0Wr ωnum r ⊢ lift σ := by
    intro r
    cases r
    · exact (CT0W_num_iff (lift σ)).symm
    · exact (CT0WR_num_iff (lift σ)).symm
  have term : ∀ r : Bool, ((if r then CT0term + {regSentence} else CT0term) ⊢ lift σ) ↔
      CT0Wr ωterm r ⊢ lift σ := by
    intro r
    cases r
    · exact (CT0W_term_iff (lift σ)).symm
    · exact (CT0WR_term_iff (lift σ)).symm
  rw [num, term]
  exact corollary_reg (Or.inl rfl) (Or.inr rfl) rA rB σ

end PropSnd.Witness
