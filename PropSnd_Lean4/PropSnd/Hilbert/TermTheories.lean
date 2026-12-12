import PropSnd.Hilbert.PolyTruth
import PropSnd.Hilbert.NonVacuous

/-!
# Round 3: Theorem 4.1 (`term-main`) — the object theories

All theories are in the language `L` of the project (arithmetic with one unary
predicate `T`), over `PAL` (equality and PA, arithmetic induction only).

* `termQuantClause`: the quantifier clause over all closed terms,
  `Sent(∀v θ) → (T(∀v θ) ↔ ∀t (ClTerm(t) → T(θ[t/v])))`, vacuous quantification
  included. With `atomClause`, `negClause`, `conjClause` it forms
  `termClauseSentence`.
* `CTtermMinus` [`CT⁻_term`]: `PAL`, the clauses above and typing. No regularity.
* `aeqSentence` [`A_=`] and `reqSentence` [`R_=`]: displays (poly-Aeq) and
  (poly-Req), quantified over all internal lists `s` (and `s'`) with
  `lh(s) > 0` of closed terms, and closed terms `r` (and `r'`); `L(s, r)` is read
  through the graph of the program `LcP`. These are single sentences: the tuples
  have internal, possibly nonstandard, length. No general simultaneous REG.
* `CTtermA = CT⁻_term + Snd + A_=`, `CTtermR = CT⁻_term + Snd + R_=`,
  `CT0term = CT⁻_term + IΔ₀(T)` [`CT_{0,term}`], with raw truth atoms.

Theorem 4.1: `CTtermA ≊ CT0term`, `CTtermR ≊ CTtermA`, `CTtermR ≊ CT0term`
(`theorem_4_1`).

End of §4: the same equivalences with the quantifier clause restricted to
nonvacuous instances in all three theories (`termQuantClauseNV`, with the premise
`FreeIn(v, θ)`; `theorem_4_1_nv`). The syntax is unchanged: vacuous quantifiers
remain sentence codes. This uses only that the two quantifiers of the polynomial
selector are nonvacuous; the converse uses no quantifier clause.
-/

namespace PropSnd.Hilbert.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open Code Poly

open private allGraph valGraph closedTermDef from PropSnd.Arithmetic.Theory

/-! ### Axioms -/

/-- The quantifier clause over all closed terms. -/
def termQuantClause : Sentence L :=
  “∀ v p f, !(lift allGraph) f v p → !(lift sentenceDef) f →
    (!tr f ↔ ∀ t g, !(lift closedTermDef) t → !(lift (ternaryApp subProg)) g v t p → !tr g)”

/-- The clauses of `CT⁻_term` (without typing). -/
def termClauseSentence : Sentence L :=
  atomClause ⋏ (negClause ⋏ (conjClause ⋏ termQuantClause))

/-- `s` is a list of closed terms. -/
def closedListDef : Semisentence ℒₒᵣ 1 :=
  “s. ∀ n, !lenDef n s → ∀ i < n, ∀ e, !nthDef e s i → !closedTermDef e”
/-- `lh(s) > 0`. -/
def nonemptyDef : Semisentence ℒₒᵣ 1 := “s. ∃ n, !lenDef n s ∧ 0 < n”
/-- `lh(s) = lh(t)`. -/
def sameLenDef : Semisentence ℒₒᵣ 2 := “s t. ∃ n, !lenDef n s ∧ !lenDef n t”
/-- `∀ i < lh(s), val(s_i) = val(r)`. -/
def valListDef : Semisentence ℒₒᵣ 2 :=
  “s r. ∀ n, !lenDef n s → ∀ i < n, ∀ e, !nthDef e s i → ∀ x, !valGraph x e → ∀ y, !valGraph y r → x = y”
/-- `∀ i < lh(s), val(s_i) = val(t_i)`. -/
def valPairDef : Semisentence ℒₒᵣ 2 :=
  “s t. ∀ n, !lenDef n s → ∀ i < n, ∀ e, !nthDef e s i → ∀ e', !nthDef e' t i →
    ∀ x, !valGraph x e → ∀ y, !valGraph y e' → x = y”
/-- `val(r) = val(r')`. -/
def valEqDef : Semisentence ℒₒᵣ 2 := “r r'. ∀ x, !valGraph x r → ∀ y, !valGraph y r' → x = y”
/-- The graph `f = L(s, r)`. -/
def lcGraph : Semisentence ℒₒᵣ 3 := binaryApp LcP

/-- `A_=` (display (poly-Aeq)). -/
def aeqSentence : Sentence L :=
  “∀ s r f, !(lift nonemptyDef) s → !(lift closedListDef) s → !(lift closedTermDef) r →
    !(lift valListDef) s r → !(lift lcGraph) f s r → !tr f”

/-- `R_=` (display (poly-Req)). -/
def reqSentence : Sentence L :=
  “∀ s s' r r' f f', !(lift nonemptyDef) s → !(lift sameLenDef) s s' → !(lift closedListDef) s →
    !(lift closedListDef) s' → !(lift closedTermDef) r → !(lift closedTermDef) r' →
    !(lift valPairDef) s s' → !(lift valEqDef) r r' → !(lift lcGraph) f s r →
    !(lift lcGraph) f' s' r' → (!tr f ↔ !tr f')”

def CTtermMinus : Theory L := PAL + {termClauseSentence} + {typing}
def CTtermA : Theory L := CTtermMinus + {sndH} + {aeqSentence}
def CTtermR : Theory L := CTtermMinus + {sndH} + {reqSentence}
def CT0term : Theory L := CTtermMinus + inductionRaw

/-! ### Readings in a model -/

section models
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

@[simp] theorem eval_closedListDef (v : Fin 1 → V) :
    Semiformula.Evalbm V v closedListDef ↔ ∀ i < len (v 0), Code.ClosedTerm (nth (v 0) i) := by
  simp [closedListDef]

@[simp] theorem eval_nonemptyDef (v : Fin 1 → V) :
    Semiformula.Evalbm V v nonemptyDef ↔ 0 < len (v 0) := by
  simp [nonemptyDef]

@[simp] theorem eval_sameLenDef (v : Fin 2 → V) :
    Semiformula.Evalbm V v sameLenDef ↔ len (v 0) = len (v 1) := by
  simp [sameLenDef]

@[simp] theorem eval_valListDef (v : Fin 2 → V) :
    Semiformula.Evalbm V v valListDef ↔ ∀ i < len (v 0), value (nth (v 0) i) = value (v 1) := by
  simp [valListDef, valGraph, (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff,
    value, Program.eval]

@[simp] theorem eval_valPairDef (v : Fin 2 → V) :
    Semiformula.Evalbm V v valPairDef ↔ ∀ i < len (v 0), value (nth (v 0) i) = value (nth (v 1) i) := by
  simp [valPairDef, valGraph, (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff,
    value, Program.eval]

@[simp] theorem eval_valEqDef (v : Fin 2 → V) :
    Semiformula.Evalbm V v valEqDef ↔ value (v 0) = value (v 1) := by
  simp [valEqDef, valGraph, (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff,
    value, Program.eval]

@[simp] theorem eval_lcGraph (v : Fin 3 → V) :
    Semiformula.Evalbm V v lcGraph ↔ v 0 = Lc (v 1) (v 2) := by
  simp [lcGraph, Lc]

theorem models_termQuantClause :
    (expanded T).toStruc ⊧ termQuantClause ↔
      ∀ v f, Sent (allQ v f) → (T (allQ v f) ↔ ∀ t, Code.ClosedTerm t → T (replace v t f)) := by
  letI expV := expanded T
  change V ⊧ₘ termQuantClause ↔ _
  simp [models_iff, expV, termQuantClause, allGraph, subProg, Program.allQ, Program.tag, Code.allQ]

theorem extractTermClauses (h : (expanded T).toStruc ⊧ termClauseSentence) : TermClauses T := by
  letI expV := expanded T
  change (V ⊧ₘ atomClause) ∧ (V ⊧ₘ negClause) ∧ (V ⊧ₘ conjClause) ∧ (V ⊧ₘ termQuantClause) at h
  obtain ⟨atC, neC, anC, quC⟩ := h
  exact ⟨⟨read_atomClause atC, read_negClause neC, read_conjClause anC⟩,
    models_termQuantClause.mp quC⟩

theorem models_aeqSentence : (expanded T).toStruc ⊧ aeqSentence ↔ AEq T := by
  letI expV := expanded T
  change V ⊧ₘ aeqSentence ↔ _
  simp [models_iff, expV, aeqSentence, AEq]
  exact ⟨fun h s r a b c d => h s r _ a b c d rfl,
    fun h s r f a b c d e => by subst e; exact h s r a b c d⟩

theorem models_reqSentence : (expanded T).toStruc ⊧ reqSentence ↔ REq T := by
  letI expV := expanded T
  change V ⊧ₘ reqSentence ↔ _
  simp [models_iff, expV, reqSentence, REq]
  refine ⟨fun h s s' r r' a e b c d f g k =>
      h s s' r r' _ _ a e.symm b (fun i hi => c i (e ▸ hi)) d f g k rfl rfl, ?_⟩
  intro h s s' r r' f f' a e b c d f₂ g k hf hf'
  subst hf hf'
  exact h s s' r r' a e.symm b (fun i hi => c i (e ▸ hi)) d f₂ g k

end models

/-! ### Completeness for theories containing `CT⁻_term` -/

theorem PAL_sub_CTtermMinus : PAL ⊆ CTtermMinus := Set.subset_union_left.trans Set.subset_union_left

theorem proveInTerm {Th : Theory L} (sub : CTtermMinus ⊆ Th) (σ : Sentence L)
    (result : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      TermClauses T → (∀ e, T e → Sent e) → (expanded T).toStruc ⊧* Th → (expanded T).toStruc ⊧ σ) :
    Th ⊢ σ :=
  proveInPA (PAL_sub_CTtermMinus.trans sub) σ fun W _ _ T hm =>
    result W T (extractTermClauses (hm.models_set (sub (Or.inl (Or.inr (Set.mem_singleton _))))))
      ((models_typing T).mp (hm.models_set (sub (Or.inr (Set.mem_singleton _))))) hm

theorem CTtermMinus_sub_A : CTtermMinus ⊆ CTtermA := Set.subset_union_left.trans Set.subset_union_left
theorem CTtermMinus_sub_R : CTtermMinus ⊆ CTtermR := Set.subset_union_left.trans Set.subset_union_left
theorem CTtermMinus_sub_0 : CTtermMinus ⊆ CT0term := Set.subset_union_left

/-! ### The implications -/

theorem CTtermA_proves_inductionRaw (p : BFormula (k+1)) : CTtermA ⊢ inductionSentenceRaw p :=
  proveInTerm CTtermMinus_sub_A _ fun _ _ _ T cl typ hm =>
    (models_inductionSentenceRaw T p).mpr fun e initial step =>
      inductionRaw_of_AEq cl.nv
        ((models_sndH T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
        (models_aeqSentence.mp (hm.models_set (Or.inr (Set.mem_singleton _))))
        typ p (packV e) initial step

theorem CT0term_proves_sndH : CT0term ⊢ sndH :=
  proveInTerm CTtermMinus_sub_0 _ fun _ _ _ T cl _ hm => (models_sndH T).mpr <|
    (propRefH_of_induction_boolean ⟨cl.neg, cl.and⟩ (thetaInduction_of_modelsRaw
      (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))).sndH

theorem CT0term_proves_aeq : CT0term ⊢ aeqSentence :=
  proveInTerm CTtermMinus_sub_0 _ fun _ _ _ _ cl _ hm => models_aeqSentence.mpr <|
    AEq_of_thetaInduction cl.toAtomBool
      (thetaInduction_of_modelsRaw (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))

theorem CTtermA_proves_req : CTtermA ⊢ reqSentence :=
  proveInTerm CTtermMinus_sub_A _ fun _ _ _ T cl _ hm => models_reqSentence.mpr <|
    REq_of_AEq cl.toAtomBool
      ((models_sndH T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
      (models_aeqSentence.mp (hm.models_set (Or.inr (Set.mem_singleton _))))

theorem CTtermR_proves_aeq : CTtermR ⊢ aeqSentence :=
  proveInTerm CTtermMinus_sub_R _ fun _ _ _ T cl _ hm => models_aeqSentence.mpr <|
    AEq_of_REq cl.toAtomBool
      ((models_sndH T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
      (models_reqSentence.mp (hm.models_set (Or.inr (Set.mem_singleton _))))

/-! ### Theorem 4.1 -/

theorem CTtermA_equiv_CT0term : CTtermA ≊ CT0term := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ ((hσ | hσ) | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CT0term_proves_sndH
    · rw [Set.mem_singleton_iff.mp hσ]; exact CT0term_proves_aeq
  · apply weakerThan_of_axioms
    rintro σ (hσ | ⟨⟨k, p⟩, rfl⟩)
    · exact Entailment.by_axm _ (Or.inl (Or.inl hσ))
    · exact CTtermA_proves_inductionRaw p

theorem CTtermR_equiv_CTtermA : CTtermR ≊ CTtermA := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ ((hσ | hσ) | hσ)
    · exact Entailment.by_axm _ (Or.inl (Or.inl hσ))
    · exact Entailment.by_axm _ (Or.inl (Or.inr hσ))
    · rw [Set.mem_singleton_iff.mp hσ]; exact CTtermA_proves_req
  · apply weakerThan_of_axioms
    rintro σ ((hσ | hσ) | hσ)
    · exact Entailment.by_axm _ (Or.inl (Or.inl hσ))
    · exact Entailment.by_axm _ (Or.inl (Or.inr hσ))
    · rw [Set.mem_singleton_iff.mp hσ]; exact CTtermR_proves_aeq

theorem CTtermR_equiv_CT0term : CTtermR ≊ CT0term :=
  CTtermR_equiv_CTtermA.trans CTtermA_equiv_CT0term

/-- Theorem 4.1 (`term-main`): `CT⁻_term + Snd + A_=`, `CT⁻_term + Snd + R_=` and
`CT_{0,term}` have the same theorems in the language with the original predicate. -/
theorem theorem_4_1 : (CTtermA ≊ CT0term) ∧ (CTtermR ≊ CTtermA) ∧ (CTtermR ≊ CT0term) :=
  ⟨CTtermA_equiv_CT0term, CTtermR_equiv_CTtermA, CTtermR_equiv_CT0term⟩

/-! ### Nonvacuous quantifier clauses (end of §4) -/

/-- The quantifier clause over all closed terms, for nonvacuous quantification. -/
def termQuantClauseNV : Sentence L :=
  “∀ v p f, !(lift allGraph) f v p → !(lift sentenceDef) f → !(lift freeInDef) v p →
    (!tr f ↔ ∀ t g, !(lift closedTermDef) t → !(lift (ternaryApp subProg)) g v t p → !tr g)”

def termClauseSentenceNV : Sentence L :=
  atomClause ⋏ (negClause ⋏ (conjClause ⋏ termQuantClauseNV))

def CTtermMinusNV : Theory L := PAL + {termClauseSentenceNV} + {typing}
def CTtermANV : Theory L := CTtermMinusNV + {sndH} + {aeqSentence}
def CTtermRNV : Theory L := CTtermMinusNV + {sndH} + {reqSentence}
def CT0termNV : Theory L := CTtermMinusNV + inductionRaw

section models
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

theorem models_termQuantClauseNV :
    (expanded T).toStruc ⊧ termQuantClauseNV ↔
      ∀ v f, Sent (allQ v f) → FreeIn v f →
        (T (allQ v f) ↔ ∀ t, Code.ClosedTerm t → T (replace v t f)) := by
  letI expV := expanded T
  change V ⊧ₘ termQuantClauseNV ↔ _
  simp [models_iff, expV, termQuantClauseNV, allGraph, subProg, freeInDef, FreeIn, Program.allQ,
    Program.tag, Code.allQ]

theorem extractTermClausesNV (h : (expanded T).toStruc ⊧ termClauseSentenceNV) : TermClausesNV T := by
  letI expV := expanded T
  change (V ⊧ₘ atomClause) ∧ (V ⊧ₘ negClause) ∧ (V ⊧ₘ conjClause) ∧ (V ⊧ₘ termQuantClauseNV) at h
  obtain ⟨atC, neC, anC, quC⟩ := h
  exact ⟨⟨read_atomClause atC, read_negClause neC, read_conjClause anC⟩,
    models_termQuantClauseNV.mp quC⟩

end models

theorem PAL_sub_CTtermMinusNV : PAL ⊆ CTtermMinusNV :=
  Set.subset_union_left.trans Set.subset_union_left

theorem proveInTermNV {Th : Theory L} (sub : CTtermMinusNV ⊆ Th) (σ : Sentence L)
    (result : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      TermClausesNV T → (∀ e, T e → Sent e) → (expanded T).toStruc ⊧* Th → (expanded T).toStruc ⊧ σ) :
    Th ⊢ σ :=
  proveInPA (PAL_sub_CTtermMinusNV.trans sub) σ fun W _ _ T hm =>
    result W T (extractTermClausesNV (hm.models_set (sub (Or.inl (Or.inr (Set.mem_singleton _))))))
      ((models_typing T).mp (hm.models_set (sub (Or.inr (Set.mem_singleton _))))) hm

theorem CTtermMinusNV_sub_A : CTtermMinusNV ⊆ CTtermANV :=
  Set.subset_union_left.trans Set.subset_union_left
theorem CTtermMinusNV_sub_R : CTtermMinusNV ⊆ CTtermRNV :=
  Set.subset_union_left.trans Set.subset_union_left
theorem CTtermMinusNV_sub_0 : CTtermMinusNV ⊆ CT0termNV := Set.subset_union_left

theorem CTtermANV_proves_inductionRaw (p : BFormula (k+1)) : CTtermANV ⊢ inductionSentenceRaw p :=
  proveInTermNV CTtermMinusNV_sub_A _ fun _ _ _ T cl typ hm =>
    (models_inductionSentenceRaw T p).mpr fun e initial step =>
      inductionRaw_of_AEq cl
        ((models_sndH T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
        (models_aeqSentence.mp (hm.models_set (Or.inr (Set.mem_singleton _))))
        typ p (packV e) initial step

theorem CT0termNV_proves_sndH : CT0termNV ⊢ sndH :=
  proveInTermNV CTtermMinusNV_sub_0 _ fun _ _ _ T cl _ hm => (models_sndH T).mpr <|
    (propRefH_of_induction_boolean ⟨cl.neg, cl.and⟩ (thetaInduction_of_modelsRaw
      (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))).sndH

theorem CT0termNV_proves_aeq : CT0termNV ⊢ aeqSentence :=
  proveInTermNV CTtermMinusNV_sub_0 _ fun _ _ _ _ cl _ hm => models_aeqSentence.mpr <|
    AEq_of_thetaInduction cl.toAtomBool
      (thetaInduction_of_modelsRaw (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))

theorem CTtermANV_proves_req : CTtermANV ⊢ reqSentence :=
  proveInTermNV CTtermMinusNV_sub_A _ fun _ _ _ T cl _ hm => models_reqSentence.mpr <|
    REq_of_AEq cl.toAtomBool
      ((models_sndH T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
      (models_aeqSentence.mp (hm.models_set (Or.inr (Set.mem_singleton _))))

theorem CTtermRNV_proves_aeq : CTtermRNV ⊢ aeqSentence :=
  proveInTermNV CTtermMinusNV_sub_R _ fun _ _ _ T cl _ hm => models_aeqSentence.mpr <|
    AEq_of_REq cl.toAtomBool
      ((models_sndH T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
      (models_reqSentence.mp (hm.models_set (Or.inr (Set.mem_singleton _))))

theorem CTtermANV_equiv_CT0termNV : CTtermANV ≊ CT0termNV := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ ((hσ | hσ) | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CT0termNV_proves_sndH
    · rw [Set.mem_singleton_iff.mp hσ]; exact CT0termNV_proves_aeq
  · apply weakerThan_of_axioms
    rintro σ (hσ | ⟨⟨k, p⟩, rfl⟩)
    · exact Entailment.by_axm _ (Or.inl (Or.inl hσ))
    · exact CTtermANV_proves_inductionRaw p

theorem CTtermRNV_equiv_CTtermANV : CTtermRNV ≊ CTtermANV := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ ((hσ | hσ) | hσ)
    · exact Entailment.by_axm _ (Or.inl (Or.inl hσ))
    · exact Entailment.by_axm _ (Or.inl (Or.inr hσ))
    · rw [Set.mem_singleton_iff.mp hσ]; exact CTtermANV_proves_req
  · apply weakerThan_of_axioms
    rintro σ ((hσ | hσ) | hσ)
    · exact Entailment.by_axm _ (Or.inl (Or.inl hσ))
    · exact Entailment.by_axm _ (Or.inl (Or.inr hσ))
    · rw [Set.mem_singleton_iff.mp hσ]; exact CTtermRNV_proves_aeq

theorem CTtermRNV_equiv_CT0termNV : CTtermRNV ≊ CT0termNV :=
  CTtermRNV_equiv_CTtermANV.trans CTtermANV_equiv_CT0termNV

/-- End of §4: Theorem 4.1 with the quantifier clauses of all three theories
restricted to nonvacuous instances. -/
theorem theorem_4_1_nv :
    (CTtermANV ≊ CT0termNV) ∧ (CTtermRNV ≊ CTtermANV) ∧ (CTtermRNV ≊ CT0termNV) :=
  ⟨CTtermANV_equiv_CT0termNV, CTtermRNV_equiv_CTtermANV, CTtermRNV_equiv_CT0termNV⟩

end PropSnd.Hilbert.Object
