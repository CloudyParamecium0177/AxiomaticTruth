import PropSnd.Hilbert.ObjectBase
import PropSnd.Hilbert.General

/-!
# Round 3: Proposition 3.3 (`PropRef` is equivalent to `IΔ₀(T)`)

Background: PA, typing and the two Boolean clauses (negation and conjunction on
sentence codes). There is no value clause for equations, no quantifier clause and
no regularity.

Forward direction (`PropRef → IΔ₀(T)`), as in the paper:

* `χ` is the sentence `0=0`, `⊥ = χ ∧ ¬χ`, `⊤ = ¬⊥`;
* `L(σ)` is `⊥` on the empty list and the ordinary left-associated disjunction
  `(…(σ₀ ∨ σ₁) ∨ …) ∨ σ_{n-1}` on a nonempty list (`ldisjP`);
* `PropRef` and the Boolean clauses give `T(L(σ)) ↔ ∃i<lh(σ) T(σᵢ)` for every
  internal sentence list (`od_of_propRef`). One direction uses an internal proof of
  `L(σ)` from the one-entry premise list `[σᵢ]` (disjunction introductions); the
  other uses an internal proof of `(⊤ ∧ L(σ)) → ⊥` from the premise list
  `[¬σ₀, …, ¬σ_{n-1}]` (case distinction along the prefixes). Both proofs have
  internal length and are built by PA induction on arithmetic predicates.
* the generalized Lemma 3.1 (`Apparatus.boundedInductionRaw`) for the apparatus
  `(L, ⊤, ⊥)`: arithmetic atoms go to `⊤`/`⊥` by their value, non-sentence truth
  atoms to `⊥`.

Reverse direction: the round-2 bounded truth induction on proof lines
(`propRef_of_thetaInduction`), which uses the Boolean clauses only.

Object level: `BPRef ≊ BInd` with `BoolBase = EQ + PA + {negClause, conjClause, typing}`.
-/

namespace PropSnd.Hilbert
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open Code

namespace Reflection

/-- `⊥ = χ ∧ ¬χ` with `χ = (0=0)`. -/
def botP : Program := .conj (.eqn .zero .zero) (.neg (.eqn .zero .zero))
/-- `⊤ = ¬⊥`. -/
def topP : Program := .neg botP
/-- Left-associated prefix disjunctions: on `⟪j, σ⟫`, the code of `σ₀ ∨ … ∨ σⱼ`. -/
def pfxP : Program :=
  .recN (.entry .arg .zero) (.disj Program.acc (.entry Program.par (.plus Program.k .one)))
/-- `L(σ)`: `⊥` on the empty list, `σ₀ ∨ … ∨ σ_{n-1}` otherwise. -/
def ldisjP : Program :=
  .condEq (.length .arg) .zero botP (.call pfxP (.pair (.minus (.length .arg) .one) .arg))

/-- The apparatus of Proposition 3.3. -/
def apparatus : Apparatus := ⟨ldisjP, topP, botP⟩

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def bot : V := Code.and zeroEq (Code.neg zeroEq)
noncomputable def top : V := Code.neg bot
noncomputable def pfx (σ j : V) : V := pfxP.eval ⟪j, σ⟫

@[simp] theorem eval_botP (x : V) : botP.eval x = bot := by
  simp [botP, bot, zeroEq]
@[simp] theorem eval_topP (x : V) : topP.eval x = top := by simp [topP, top]

theorem pfx_zero (σ : V) : pfx σ 0 = nth σ 0 := by simp [pfx, pfxP]
theorem pfx_succ (σ j : V) : pfx σ (j+1) = Code.or (pfx σ j) (nth σ (j+1)) := by
  simp [pfx, pfxP, Program.acc, Program.par, Program.k]

theorem ldisj_eq (σ : V) :
    ldisjP.eval σ = if len σ = 0 then bot else pfx σ (len σ - 1) := by
  simp [ldisjP, pfx]

theorem sent_bot : Sent (bot : V) := sentAnd _ _ sentZeroEq (sentNeg _ sentZeroEq)
theorem sent_top : Sent (top : V) := sentNeg _ sent_bot

theorem sent_pfx {σ : V} (hs : SentSeq σ) (j : V) : j < len σ → Sent (pfx σ j) := by
  induction j using paInd
  · unfold pfx; arith_def
  case z => intro h; rw [pfx_zero]; exact sentEntry hs _
  case step j ih =>
    intro h
    rw [pfx_succ]
    exact sentOr _ _ (ih (lt_trans (by simp) h)) (sentEntry hs _)

theorem legal : apparatus.Legal V where
  d s hs := by
    change Sent (ldisjP.eval s)
    rw [ldisj_eq]; split
    · exact sent_bot
    · exact sent_pfx hs _ (tsub_lt_self (pos_iff_ne_zero.mpr ‹_›) one_pos)
  tt _ := by simpa [apparatus] using sent_top
  ff _ := by simpa [apparatus] using sent_bot

section proofs
variable {Γ : V}

/-- `p ⊢ f → p` (the K rule) from the fixed schemes. -/
theorem kRule {p : V} (f : V) (h : HPr Γ p) (sp : Sent p) (sf : Sent f) : HPr Γ (imp f p) :=
  HRules.trans f (Code.and p f) p (HRules.attach p f h sp sf) (HRules.projLeft p f sp sf)
    sf (sentAnd _ _ sp sf) sp

/-- Disjunction introduction along the prefixes: from a premise `σᵢ`, every prefix
disjunction `σ₀ ∨ … ∨ σⱼ` with `i ≤ j < n` is provable. -/
theorem prefix_intro {σ i : V} (hs : SentSeq σ) (hi : i < len σ) (hp : HPr Γ (nth σ i)) (d : V) :
    i + d < len σ → HPr Γ (pfx σ (i + d)) := by
  induction d using paInd
  · unfold pfx; arith_def
  case z =>
    intro _
    rcases zero_or_succ i with rfl | ⟨j, rfl⟩
    · simpa [pfx_zero] using hp
    · simp only [add_zero, pfx_succ]
      have sj : Sent (pfx σ j) := sent_pfx hs j (lt_trans (by simp) hi)
      exact HPr.mp (HRules.injRight _ _ sj (sentEntry hs _)) hp
  case step d ih =>
    intro h
    rw [← add_assoc, pfx_succ]
    have lt : i + d < len σ := lt_trans (by simp) h
    exact HPr.mp (HRules.injLeft _ _ (sent_pfx hs _ lt) (sentEntry hs _)) (ih lt)

/-- Refutation along the prefixes: if every `¬σᵢ` is provable, then so is
`(⊤ ∧ (σ₀ ∨ … ∨ σⱼ)) → ⊥` for every `j < n`. -/
theorem prefix_refute {σ : V} (hs : SentSeq σ)
    (hneg : ∀ i < len σ, HPr Γ (Code.neg (nth σ i))) (j : V) :
    j < len σ → HPr Γ (imp (Code.and top (pfx σ j)) bot) := by
  have refute : ∀ i < len σ, HPr Γ (imp (Code.and top (nth σ i)) bot) := fun i hi =>
    HRules.impossible top (nth σ i) (nth σ i) bot
      (HRules.projRight _ _ sent_top (sentEntry hs _))
      (kRule top (hneg i hi) (sentNeg _ (sentEntry hs _)) sent_top)
      sent_top (sentEntry hs _) (sentEntry hs _) sent_bot
  induction j using paInd
  · unfold pfx; arith_def
  case z => intro h; rw [pfx_zero]; exact refute 0 h
  case step j ih =>
    intro h
    have lt : j < len σ := lt_trans (by simp) h
    rw [pfx_succ]
    exact HRules.orCases top bot _ _ (ih lt) (refute _ h)
      sent_top sent_bot (sent_pfx hs _ lt) (sentEntry hs _)

end proofs

/-- The negations of the entries of a list, as an internal list of the same length. -/
noncomputable def negList (σ : V) : V :=
  Program.tab (.neg (.entry Program.par Program.k)) (len σ) σ

theorem negList_nth (σ i : V) (hi : i < len σ) : nth (negList σ) i = Code.neg (nth σ i) := by
  simp [negList, Program.tab_entry _ _ _ _ hi, Program.par, Program.k]

theorem len_negList (σ : V) : len (negList σ) = len σ := Program.len_tab ..

/-- `PropRef` and the Boolean clauses give the exact truth condition of `L(σ)` for
every internal sentence list. -/
theorem od_of_propRef {T : V → Prop} (bc : BooleanClauses T) (pr : PropRefH T)
    (σ : V) (hs : SentSeq σ) : T (ldisjP.eval σ) ↔ ∃ i < len σ, T (nth σ i) := by
  have notBot : ¬ T (bot : V) := by
    rw [bot, bc.and _ _ sentZeroEq (sentNeg _ sentZeroEq), bc.neg _ sentZeroEq]; tauto
  have isTop : T (top : V) := (bc.neg _ sent_bot).mpr notBot
  rw [ldisj_eq]
  split
  · simp [*]
  rename_i ne
  have pos : 0 < len σ := pos_iff_ne_zero.mpr ne
  have last : len σ - 1 < len σ := tsub_lt_self pos one_pos
  constructor
  · intro hL
    by_contra none
    push_neg at none
    have prem : ∀ j < len (negList σ), T (nth (negList σ) j) := by
      intro j hj
      rw [len_negList] at hj
      rw [negList_nth _ _ hj, bc.neg _ (sentEntry hs _)]
      exact none j hj
    have seq : SentSeq (negList σ) := by
      intro j hj
      rw [len_negList] at hj
      rw [negList_nth _ _ hj]; exact sentNeg _ (sentEntry hs _)
    have hneg : ∀ i < len σ, HPr (negList σ) (Code.neg (nth σ i)) := fun i hi => by
      rw [← negList_nth _ _ hi]
      exact HPr.premise (by rwa [len_negList]) (seq i (by rwa [len_negList]))
    have sP := sent_pfx hs _ last
    have proof := prefix_refute hs hneg _ last
    have := pr _ _ seq prem (sentImp _ _ (sentAnd _ _ sent_top sP) sent_bot) proof
    rw [bc.impl (sentAnd _ _ sent_top sP) sent_bot, bc.and _ _ sent_top sP] at this
    exact notBot (this ⟨isTop, hL⟩)
  · rintro ⟨i, hi, hT⟩
    let Γ : V := concat 0 (nth σ i)
    have lenΓ : len Γ = 1 := by simp [Γ]
    have nthΓ : nth Γ 0 = nth σ i := by simp [Γ]
    have seq : SentSeq Γ := by
      intro j hj
      rw [lenΓ, lt_one_iff_eq_zero] at hj
      rw [hj, nthΓ]; exact sentEntry hs _
    have prem : ∀ j < len Γ, T (nth Γ j) := by
      intro j hj
      rw [lenΓ, lt_one_iff_eq_zero] at hj
      rw [hj, nthΓ]; exact hT
    have hp : HPr Γ (nth σ i) := by
      rw [← nthΓ]; exact HPr.premise (by simp [lenΓ]) (by rw [nthΓ]; exact sentEntry hs _)
    have le : i ≤ len σ - 1 := le_tsub_of_add_le_right (succ_le_iff_lt.mpr hi)
    obtain ⟨d, hd⟩ := le_iff_exists_add.mp le
    have proof := prefix_intro hs hi hp d (hd ▸ last)
    rw [← hd] at proof
    exact pr _ _ seq prem (sent_pfx hs _ last) proof

/-- The apparatus `(L, ⊤, ⊥)` is good for every `T` with the Boolean clauses and
`PropRef`. -/
theorem good {T : V → Prop} (bc : BooleanClauses T) (pr : PropRefH T) : apparatus.Good T where
  boolean := bc
  od s hs := od_of_propRef bc pr s hs
  tt _ := by
    simpa [apparatus] using (bc.neg _ sent_bot).mpr (by
      rw [bot, bc.and _ _ sentZeroEq (sentNeg _ sentZeroEq), bc.neg _ sentZeroEq]; tauto)
  ff _ := by
    simpa [apparatus, bot] using
      (by rw [bc.and _ _ sentZeroEq (sentNeg _ sentZeroEq), bc.neg _ sentZeroEq]; tauto :
        ¬ T (Code.and zeroEq (Code.neg zeroEq)))

/-- Proposition 3.3, forward direction, at the model level: over typing and the
Boolean clauses, `PropRef` gives every bounded induction instance for the original
predicate, with arbitrary (possibly nonstandard) parameters. -/
theorem inductionRaw_of_propRef {T : V → Prop} (bc : BooleanClauses T) (pr : PropRefH T)
    (typ : ∀ e, T e → Sent e) (φ : BFormula (k+1)) (params : V)
    (initial : φ.holdsRaw T (adjoin 0 params))
    (step : ∀ i : V, φ.holdsRaw T (adjoin i params) → φ.holdsRaw T (adjoin (i+1) params)) :
    ∀ i : V, φ.holdsRaw T (adjoin i params) :=
  Apparatus.boundedInductionRaw legal (good bc pr) typ φ params initial step

end Reflection
end PropSnd.Hilbert

/-! ### Object theories -/

namespace PropSnd.Hilbert.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object

/-- PA, typing and the Boolean clauses (no value clause, no quantifier clause, no
regularity). -/
def BoolBase : Theory L := PAL + {negClause} + {conjClause} + {typing}
/-- `BoolBase + PropRef`. -/
def BPRef : Theory L := BoolBase + {propRefH}
/-- `BoolBase + IΔ₀(T)` (raw truth atoms). -/
def BInd : Theory L := BoolBase + inductionRaw

theorem PAL_sub_BoolBase : PAL ⊆ BoolBase :=
  Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)

section models
variable {W : Type} [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] {T : W → Prop} {Th : Theory L}

theorem read_BoolBase (sub : BoolBase ⊆ Th) (hm : (expanded T).toStruc ⊧* Th) :
    BooleanClauses T ∧ (∀ e, T e → Code.Sent e) :=
  ⟨read_boolean (hm.models_set (sub (Or.inl (Or.inl (Or.inr (Set.mem_singleton _))))))
      (hm.models_set (sub (Or.inl (Or.inr (Set.mem_singleton _))))),
    (models_typing T).mp (hm.models_set (sub (Or.inr (Set.mem_singleton _))))⟩

end models

theorem BInd_proves_propRefH : BInd ⊢ propRefH :=
  proveInPA (PAL_sub_BoolBase.trans Set.subset_union_left) _ fun _ _ _ T hm =>
    (models_propRefH T).mpr fun _ _ _ prem _ hf =>
      propRef_of_thetaInduction (read_BoolBase Set.subset_union_left hm).1
        (thetaInduction_of_modelsRaw (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩))) prem hf

theorem BPRef_proves_inductionRaw (p : BFormula (k+1)) : BPRef ⊢ inductionSentenceRaw p :=
  proveInPA (PAL_sub_BoolBase.trans Set.subset_union_left) _ fun _ _ _ T hm =>
    (models_inductionSentenceRaw T p).mpr fun e initial step =>
      Reflection.inductionRaw_of_propRef (read_BoolBase Set.subset_union_left hm).1
        ((models_propRefH T).mp (hm.models_set (Or.inr (Set.mem_singleton _))))
        (read_BoolBase Set.subset_union_left hm).2 p (packV e) initial step

/-- Proposition 3.3: over PA, typing and the Boolean clauses, `PropRef` and
`IΔ₀(T)` have the same consequences. -/
theorem BPRef_equiv_BInd : BPRef ≊ BInd := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ (hσ | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact BInd_proves_propRefH
  · apply weakerThan_of_axioms
    rintro σ (hσ | ⟨⟨k, p⟩, rfl⟩)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · exact BPRef_proves_inductionRaw p

end PropSnd.Hilbert.Object
