import PropSnd.Hilbert.ObjectBase
import PropSnd.Hilbert.General

/-!
# Round 3 (G9): the induction equivalences with nonvacuous quantifier clauses

The quantifier clause of `Clauses` covers every sentence `∀v φ`, vacuous
quantification included. Here it is weakened to the instances where `v` occurs
free in `φ` (`FreeIn v φ`, see `ObjectBase.lean`):

    Sent(∀v φ) ∧ FreeIn(v, φ) → (T(∀v φ) ↔ ∀a T(φ(ā))).

The syntax is unchanged: formula codes with a vacuous quantifier remain sentence
codes, may occur in proofs, and are subject to the Boolean clauses, typing,
`Snd` and the induction schemes like every other sentence. Only the clause that
evaluates the quantifier is restricted.

Results:

* `exactDisjunctionNV`: the nonvacuous clauses and Hilbert `Snd` give the exact
  truth condition (od) of the outer disjunction `D`. The two quantifier instances
  used by the round-2 proof (`∃0 body(s)` and `∃1 (ā + S(v₁) = b̄)`) are
  nonvacuous (`freeIn_body`, `freeIn_boundEq`); the rest is the round-2 proof
  (`Realization.exact_of_instance_proofs` with the Hilbert certificate
  `modelCertificateH`).
* `CSndNV_equiv_CIndNV`, `CTSndNV_equiv_CT0NV`: the two deductive equivalences of
  round 2 with `quantClauseNV` in place of `quantClause`. The forward direction is
  the generalized Lemma 3.1 (`Apparatus.boundedInduction`) for the round-2
  apparatus; the reverse direction is the round-2 bounded truth induction on
  proof lines, which uses the Boolean clauses only.

This module does not contain the construction of Appendix A of the paper (the
predicate `ν` that restores the full quantifier clause, used to transfer the
nonconservativity results). That is a different construction and is not
formalized here.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The value and Boolean clauses, and the numeral clause for `∀` restricted to
nonvacuous quantification. -/
structure NVClauses (T : V → Prop) : Prop extends AtomBool T where
  allQ : ∀ v f, Sent (allQ v f) → FreeIn v f → (T (allQ v f) ↔ ∀ a, T (replace v (num a) f))

/-- The full clauses contain the nonvacuous ones. -/
theorem Clauses.nv {T : V → Prop} (cl : Clauses T) : NVClauses T :=
  ⟨cl.toAtomBool, fun v f h _ => cl.allQ v f h⟩

theorem num_one_ne_variableTerm (v : V) : num (1 : V) ≠ variableTerm v := by
  intro h; have := congrArg value h; simp at this

/-- The quantifier `∃1` of `bound (num a) b` is not vacuous. -/
theorem freeIn_boundEq (a b : V) : FreeIn 1 (boundEq (num a) b) := by
  refine ⟨num 1, fun e => ?_⟩
  rw [sub_boundEq] at e
  unfold boundEq at e
  exact num_one_ne_variableTerm 1 (succ_inj (add_inj (eqn_inj e).1).2)

/-- The quantifier `∃0` of `D s = ∃0 body(s)` is not vacuous. -/
theorem freeIn_body (s : V) (hs : SentSeq s) : FreeIn 0 (body s) := by
  refine ⟨num 1, fun e => ?_⟩
  rw [sub_body _ _ hs] at e
  unfold body bound boundEq at e
  exact num_one_ne_variableTerm 0
    (add_inj (eqn_inj (exQ_inj (and_inj e).1).2).1).1

namespace NVClauses
variable {T : V → Prop} (cl : NVClauses T)
include cl

theorem existential {v f : V} (h : Only v f) (free : FreeIn v f)
    (instClosed : ∀ a, Sent (replace v (num a) f)) :
    T (exQ v f) ↔ ∃ a, T (replace v (num a) f) := by
  unfold exQ
  rw [cl.neg _ (sent_all (only_neg h)), cl.allQ _ _ (sent_all (only_neg h)) (freeIn_neg free)]
  simp only [Code.sub_neg, cl.neg _ (instClosed _), Classical.not_forall, Classical.not_not]

theorem bound_correct (a b : V) : T (bound (num a) b) ↔ a<b := by
  rw [bound, cl.existential (bound_only a b) (freeIn_boundEq a b)
    (by intro j x r; rw [sub_boundEq]; simp)]
  simp only [sub_boundEq, cl.atom _ _ (add_num_closed _ _) (num_closed _), val_add,val_succ,val_num]
  constructor
  · rintro ⟨j, rfl⟩; simp
  · intro h
    obtain ⟨j,e⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr h)
    exact ⟨j, by simpa [add_assoc, add_comm j] using e.symm⟩

end NVClauses

/-- (od) from the nonvacuous clauses and Hilbert `Snd`, for every internal sentence
list (of any, possibly nonstandard, length). The proof is that of
`exactDisjunctionH`, with the two quantifier instances read by the nonvacuous
clause. -/
theorem exactDisjunctionNV {T : V → Prop} (cl : NVClauses T) (snd : SndH T) : OuterDisj T := by
  intro s hs
  rw [D_eq]
  by_cases empty : len s=0
  · rw [if_pos empty]
    simp [empty,cl.neg _ sentZeroEq,cl.atomTrue]
  rw [if_neg empty]
  let C := cl.propositional
  apply PropSnd.Realization.exact_of_instance_proofs C (fun f => HPr (0 : V) f.val)
    (fun f h => snd _ f.property h) (fun i => i < len s)
    (fun i => ⟨bound (num i) (len s), bound_closed _ _⟩)
    (fun i => ⟨Mx s (num i) (len s),sentMx hs _ _⟩)
    (fun i => ⟨nth s i,sentEntry hs _⟩) ⟨E (len s),sentE _⟩
    ⟨exQ 0 (body s),sent_ex (body_only s hs)⟩ (cl.anchors _) (fun i => cl.bound_correct i _)
  · have instClosed (a : V) : Sent (replace 0 (num a) (body s)) := by
      rw [sub_body _ _ hs]; exact sentAnd _ _ (bound_closed _ _) (sentMx hs _ _)
    simpa only [sub_body _ _ hs] using cl.existential (body_only s hs) (freeIn_body s hs) instClosed
  · intro i hi
    simpa only [theta_eq _ _ hs] using modelCertificateH (Γ := (0 : V)) s i hs hi

/-- Lemma 3.1 with nonvacuous clauses (`T_s` reading). -/
theorem boundedInductionNV {T : V → Prop} (cl : NVClauses T) (snd : SndH T)
    (φ : BFormula (k+1)) (params : V)
    (initial : φ.holds T (adjoin 0 params))
    (step : ∀ i : V, φ.holds T (adjoin i params) → φ.holds T (adjoin (i+1) params)) :
    ∀ i : V, φ.holds T (adjoin i params) :=
  Apparatus.boundedInduction Apparatus.selectorApparatus_legal
    (Apparatus.selectorApparatus_good cl.toAtomBool (exactDisjunctionNV cl snd)) φ params initial step

/-- Lemma 3.1 with nonvacuous clauses, for the original predicate under typing. -/
theorem boundedInductionRawNV {T : V → Prop} (cl : NVClauses T) (snd : SndH T)
    (typ : ∀ e, T e → Sent e) (φ : BFormula (k+1)) (params : V)
    (initial : φ.holdsRaw T (adjoin 0 params))
    (step : ∀ i : V, φ.holdsRaw T (adjoin i params) → φ.holdsRaw T (adjoin (i+1) params)) :
    ∀ i : V, φ.holdsRaw T (adjoin i params) :=
  Apparatus.boundedInductionRaw Apparatus.selectorApparatus_legal
    (Apparatus.selectorApparatus_good cl.toAtomBool (exactDisjunctionNV cl snd)) typ φ params
    initial step

end PropSnd.Hilbert

/-! ### Object theories -/

namespace PropSnd.Hilbert.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open Code

open private allGraph instGraph from PropSnd.Arithmetic.Theory

/-- The numeral clause for `∀`, only for nonvacuous quantification. -/
def quantClauseNV : Sentence L :=
  “∀ v p f, !(lift allGraph) f v p → !(lift sentenceDef) f → !(lift freeInDef) v p →
    (!tr f ↔ ∀ a g, !(lift instGraph) g v a p → !tr g)”

/-- The compositional clauses with the nonvacuous quantifier clause. -/
def clauseSentenceNV : Sentence L := atomClause ⋏ (negClause ⋏ (conjClause ⋏ quantClauseNV))

def CbaseNV : Theory L := PAL + {clauseSentenceNV}
def CTminusNV : Theory L := CbaseNV + {typing}
def CSndNV : Theory L := CbaseNV + {sndH}
def CIndNV : Theory L := CbaseNV + inductionTs
def CTSndNV : Theory L := CTminusNV + {sndH}
def CT0NV : Theory L := CTminusNV + inductionRaw

section models
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

theorem read_quantClauseNV (h : (expanded T).toStruc ⊧ quantClauseNV) :
    ∀ v f, Sent (allQ v f) → FreeIn v f → (T (allQ v f) ↔ ∀ a, T (replace v (num a) f)) := by
  letI expV := expanded T
  change V ⊧ₘ quantClauseNV at h
  simpa [models_iff, expV, quantClauseNV, allGraph, instGraph, freeInDef, FreeIn, subProg,
    Program.allQ, Program.tag, Code.allQ] using h

theorem extractNVClauses (h : (expanded T).toStruc ⊧ clauseSentenceNV) : NVClauses T := by
  letI expV := expanded T
  change (V ⊧ₘ atomClause) ∧ (V ⊧ₘ negClause) ∧ (V ⊧ₘ conjClause) ∧ (V ⊧ₘ quantClauseNV) at h
  obtain ⟨atC, neC, anC, quC⟩ := h
  exact ⟨⟨read_atomClause atC, read_negClause neC, read_conjClause anC⟩, read_quantClauseNV quC⟩

end models

theorem PAL_sub_CbaseNV : PAL ⊆ CbaseNV := Set.subset_union_left
theorem CbaseNV_sub_CSndNV : CbaseNV ⊆ CSndNV := Set.subset_union_left
theorem CbaseNV_sub_CIndNV : CbaseNV ⊆ CIndNV := Set.subset_union_left
theorem CbaseNV_sub_CTSndNV : CbaseNV ⊆ CTSndNV := Set.subset_union_left.trans Set.subset_union_left
theorem CbaseNV_sub_CT0NV : CbaseNV ⊆ CT0NV := Set.subset_union_left.trans Set.subset_union_left

/-- Completeness for theories containing `CbaseNV`, with the nonvacuous clauses read
off the model. -/
theorem proveInNV {Th : Theory L} (sub : CbaseNV ⊆ Th) (σ : Sentence L)
    (result : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      NVClauses T → (expanded T).toStruc ⊧* Th → (expanded T).toStruc ⊧ σ) : Th ⊢ σ :=
  proveInPA (PAL_sub_CbaseNV.trans sub) σ fun W _ _ T hm =>
    result W T (extractNVClauses (hm.models_set (sub (Or.inr (Set.mem_singleton _))))) hm

/-! The reverse direction uses the Boolean clauses only. -/

theorem propRefH_of_Ts_boolean {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}
    (bc : BooleanClauses T) (ind : ThetaInduction (Ts T)) : PropRefH T :=
  fun _ _ hΓ prem _ hf =>
    (propRef_of_thetaInduction bc.ts ind (fun j hj => ⟨hΓ j hj, prem j hj⟩) hf).2

theorem propRefH_of_induction_boolean {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}
    (bc : BooleanClauses T) (ind : ThetaInduction T) : PropRefH T :=
  fun _ _ _ prem _ hf => propRef_of_thetaInduction bc ind prem hf

theorem CIndNV_proves_propRefH : CIndNV ⊢ propRefH :=
  proveInNV CbaseNV_sub_CIndNV _ fun _ _ _ T cl hm => (models_propRefH T).mpr <|
    propRefH_of_Ts_boolean ⟨cl.neg, cl.and⟩ (thetaInduction_of_models
      (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))

theorem CIndNV_proves_sndH : CIndNV ⊢ sndH :=
  proveInNV CbaseNV_sub_CIndNV _ fun _ _ _ T cl hm => (models_sndH T).mpr <|
    (propRefH_of_Ts_boolean ⟨cl.neg, cl.and⟩ (thetaInduction_of_models
      (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))).sndH

theorem CSndNV_proves_induction (p : BFormula (k+1)) : CSndNV ⊢ inductionSentence p :=
  proveInNV CbaseNV_sub_CSndNV _ fun _ _ _ T cl hm =>
    (models_inductionSentence T p).mpr fun e initial step =>
      boundedInductionNV cl ((models_sndH T).mp (hm.models_set (Or.inr (Set.mem_singleton _))))
        p (packV e) initial step

/-- G9, without typing: `C_nv + Snd` and `C_nv + IΔ₀(T_s)` have the same theorems. -/
theorem CSndNV_equiv_CIndNV : CSndNV ≊ CIndNV := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ (hσ | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CIndNV_proves_sndH
  · apply weakerThan_of_axioms
    rintro σ (hσ | ⟨⟨k, p⟩, rfl⟩)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · exact CSndNV_proves_induction p

theorem CT0NV_proves_propRefH : CT0NV ⊢ propRefH :=
  proveInNV CbaseNV_sub_CT0NV _ fun _ _ _ T cl hm => (models_propRefH T).mpr <|
    propRefH_of_induction_boolean ⟨cl.neg, cl.and⟩ (thetaInduction_of_modelsRaw
      (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))

theorem CT0NV_proves_sndH : CT0NV ⊢ sndH :=
  proveInNV CbaseNV_sub_CT0NV _ fun _ _ _ T cl hm => (models_sndH T).mpr <|
    (propRefH_of_induction_boolean ⟨cl.neg, cl.and⟩ (thetaInduction_of_modelsRaw
      (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))).sndH

theorem CTSndNV_proves_inductionRaw (p : BFormula (k+1)) : CTSndNV ⊢ inductionSentenceRaw p :=
  proveInNV CbaseNV_sub_CTSndNV _ fun _ _ _ T cl hm =>
    (models_inductionSentenceRaw T p).mpr fun e initial step =>
      boundedInductionRawNV cl ((models_sndH T).mp (hm.models_set (Or.inr (Set.mem_singleton _))))
        ((models_typing T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
        p (packV e) initial step

/-- G9 with typing, for the original predicate: `CT⁻_nv + Snd` and
`CT_{0,nv} = CT⁻_nv + IΔ₀(T)` have the same theorems. -/
theorem CTSndNV_equiv_CT0NV : CTSndNV ≊ CT0NV := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ (hσ | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CT0NV_proves_sndH
  · apply weakerThan_of_axioms
    rintro σ (hσ | ⟨⟨k, p⟩, rfl⟩)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · exact CTSndNV_proves_inductionRaw p

end PropSnd.Hilbert.Object
