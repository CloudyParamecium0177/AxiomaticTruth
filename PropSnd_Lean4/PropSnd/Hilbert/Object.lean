import PropSnd.Hilbert.Reverse
import PropSnd.Arithmetic.Schema

/-!
# Round 2 (G3): deductive equivalences of the object theories

All theories below are first-order theories in the one language `L` of the
original project (Foundation's `ℒₒᵣ` with one unary relation symbol `T`), with
Foundation's logic with equality (`𝗘𝗤`). They share the same arithmetic part
(PA, lifted to `L`; induction only for arithmetic formulas) and the same
compositional clauses, the first four conjuncts of the original theory `U`:

* `atomClause`: the value clause for closed equations;
* `negClause`, `conjClause`: the Boolean clauses on sentence codes;
* `quantClause`: the numeral clause for `∀`, vacuous quantification included.

The theories (paper notation in brackets; the Hilbert calculus is the one of
`PropSnd.Hilbert.Calculus`):

* `Cbase` [`C`]: the clauses without typing;
* `CTminus` [`CT⁻_un`]: `Cbase` with typing `T(e) → Sent(e)`;
* `CSnd`, `CTSnd` [`C + Snd`, `CT⁻_un + Snd`]: with the axiom `sndH`;
* `CInd` [`C + IΔ₀(T_s)`]: with the original induction sentences
  `Object.inductionSentence p`, whose truth atom `T(t)` is expanded as
  `Sent(t) ∧ T(t)`;
* `CT0` [`CT_{0,un} = CT⁻_un + IΔ₀(T)`]: with `inductionSentenceRaw p`, whose truth
  atom is the raw `T(t)`.

The induction schemes contain one sentence `∀params (φ(0) → ∀x(φ(x) → φ(x+1)) → ∀x φ(x))`
for every bounded formula `φ` of `BFormula` (G6 in the round-1 report: the
schemes range over the `BFormula` presentation of bounded formulas).

Main results (`Th₁ ≊ Th₂`: the same theorems, Foundation's `Entailment.Equiv`):

* `CTSnd_equiv_CT0 : CTSnd ≊ CT0` — Theorem 1 of the core proof (the equivalence
  `CT⁻_un + PropSnd ≡ CT_{0,un}`), for the Hilbert calculus;
* `CSnd_equiv_CInd : CSnd ≊ CInd` — the `T_s` version without typing;
* `CT0_proves_propRefH`, `CInd_proves_propRefH`: the bounded induction theories
  prove `PropRef` (full paper Proposition 3.2).

Every theorem is proved by Foundation's completeness theorem from a statement
about all models: a model of `Cbase` is (up to the presentation lemma) a model `W`
of PA with an arbitrary predicate `T` satisfying `Clauses T`. Nothing is assumed
about `T` beyond the axioms of the theory at hand.
-/

namespace PropSnd.Hilbert.Object
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
open Code

open private eqGraph conjGraph allGraph instGraph valGraph presentation from PropSnd.Arithmetic.Theory
open private pack formulaEval from PropSnd.Arithmetic.Schema

/-! ### Axioms -/

/-- The compositional clauses: the first four conjuncts of the original `U`. -/
def clauseSentence : Sentence L := atomClause ⋏ (negClause ⋏ (conjClause ⋏ quantClause))

/-- Typing: `∀e (T(e) → Sent(e))`. -/
def typing : Sentence L := “∀ e, !tr e → !(lift sentenceDef) e”

/-- Hilbert `Snd`: every sentence with an internal Hilbert proof from the empty
premise list is true. -/
def sndH : Sentence L := “∀ f, !(lift sentenceDef) f → (∃ p, !(lift hproofDef) 0 p f) → !tr f”

/-- Hilbert `PropRef`: for every internal list `g` of true sentences, every sentence
with an internal Hilbert proof from `g` is true. -/
def propRefH : Sentence L :=
  “∀ g f, !(lift sentenceSeqDef) g →
    (∀ n, !(lift lenDef) n g → ∀ j < n, ∀ x, !(lift nthDef) x g j → !tr x) →
    !(lift sentenceDef) f → (∃ p, !(lift hproofDef) g p f) → !tr f”

/-- The bounded formulas of `BFormula` with the raw truth atom `T(t)`. -/
def formulaRaw : BFormula k → Semisentence L k
  | .eqt t u => .rel Language.Eq.eq ![term t, term u]
  | .less t u => .rel Language.LT.lt ![term t, term u]
  | .truth t => (Rew.subst ![term t]) ▹ tr
  | .neg p => ∼formulaRaw p
  | .conj p q => formulaRaw p ⋏ formulaRaw q
  | .exLt t p => (formulaRaw p).bexLT (term t)

/-- The universal closure of `φ(0) → ∀x(φ(x) → φ(x+1)) → ∀x φ(x)`, for a formula
whose variable `0` is the induction variable (the construction of the original
`Object.inductionSentence`). -/
def inductionOf (f : Semisentence L (k+1)) : Sentence L :=
  let init : Semisentence L k := (Rew.subst ((‘0’ : Semiterm L Empty k) :> fun i => #i)) ▹ f
  let next : Semisentence L (k+1) :=
    (Rew.subst ((‘!!(#0) + 1’ : Semiterm L Empty (k+1)) :> fun i : Fin k => #i.succ)) ▹ f
  ∀* (init ➝ (∀' (f ➝ next)) ➝ ∀' f)

theorem inductionSentence_eq (p : BFormula (k+1)) :
    inductionSentence p = inductionOf (formula p) := rfl

/-- The induction sentence of `p` with the raw truth atom. -/
def inductionSentenceRaw (p : BFormula (k+1)) : Sentence L := inductionOf (formulaRaw p)

/-- `IΔ₀(T_s)`: the original induction sentences. -/
def inductionTs : Theory L := Set.range fun x : (k : ℕ) × BFormula (k+1) => inductionSentence x.2
/-- `IΔ₀(T)`: the induction sentences with the raw truth atom. -/
def inductionRaw : Theory L := Set.range fun x : (k : ℕ) × BFormula (k+1) => inductionSentenceRaw x.2

/-! ### Theories -/

/-- `C`: equality, PA in the language `L`, and the compositional clauses. -/
def Cbase : Theory L := 𝗘𝗤 + ((𝗣𝗔 : Theory ℒₒᵣ).lMap incl) + {clauseSentence}
/-- `CT⁻_un`: `C` with typing. -/
def CTminus : Theory L := Cbase + {typing}
def CSnd : Theory L := Cbase + {sndH}
def CInd : Theory L := Cbase + inductionTs
def CTSnd : Theory L := CTminus + {sndH}
def CT0 : Theory L := CTminus + inductionRaw

theorem Cbase_sub_CSnd : Cbase ⊆ CSnd := Set.subset_union_left
theorem Cbase_sub_CInd : Cbase ⊆ CInd := Set.subset_union_left
theorem Cbase_sub_CTSnd : Cbase ⊆ CTSnd := Set.subset_union_left.trans Set.subset_union_left
theorem Cbase_sub_CT0 : Cbase ⊆ CT0 := Set.subset_union_left.trans Set.subset_union_left

/-! ### Models -/

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Standard-length parameter lists as internal vectors (as in `Schema.lean`). -/
noncomputable def packV : {n : ℕ} → (Fin n → V) → V
  | 0, _ => 0
  | _+1, e => adjoin (e 0) (packV (fun i => e i.succ))

@[simp] theorem packV_cons (x : V) (e : Fin k → V) : packV (x :> e) = adjoin x (packV e) := rfl

/-- `packV` is the (private) `pack` of `Schema.lean`. -/
@[simp] theorem pack_eq_packV (e : Fin k → V) : pack e = packV e := by
  induction k with
  | zero => rfl
  | succ n ih =>
    change adjoin (e 0) (pack fun i => e i.succ) = adjoin (e 0) (packV fun i => e i.succ)
    rw [ih]

@[simp] theorem packV_get (e : Fin k → V) (i : Fin k) : nth (packV e) (i.val : V) = e i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [packV]
    | succ i => simp [packV, Nat.cast_succ, ih]

theorem thetaParams_eq (c d m B : V) : thetaParams c d m B = packV ![c, d, m, B] := by
  simp [packV, thetaParams]

@[simp] theorem formulaEvalV (T : V → Prop) (p : BFormula k) (e : Fin k → V) :
    Semiformula.Eval (expanded T) e Empty.elim (formula p) ↔ p.holds T (packV e) := by
  rw [← pack_eq_packV]; exact formulaEval T p e

@[simp] theorem formulaRawEval (T : V → Prop) (p : BFormula k) (e : Fin k → V) :
    Semiformula.Eval (expanded T) e Empty.elim (formulaRaw p) ↔ p.holdsRaw T (packV e) := by
  letI expV := expanded T
  induction p with
  | eqt t u => simp [formulaRaw, BFormula.holdsRaw]
  | less t u => simp [formulaRaw, BFormula.holdsRaw]
  | truth t => simp [formulaRaw, BFormula.holdsRaw]
  | neg p ih => simp [formulaRaw, BFormula.holdsRaw, ih]
  | conj p q ip iq => simp [formulaRaw, BFormula.holdsRaw, ip, iq]
  | exLt t p ih => simp [formulaRaw, BFormula.holdsRaw, ih]

omit [V ⊧ₘ* 𝗣𝗔] in
/-- The meaning of an induction sentence in a model: induction along the whole
model, for every standard-length list of parameters. -/
theorem models_inductionOf (T : V → Prop) (f : Semisentence L (k+1)) :
    (expanded T).toStruc ⊧ inductionOf f ↔
      ∀ e : Fin k → V, Semiformula.Eval (expanded T) (0 :> e) Empty.elim f →
        (∀ x, Semiformula.Eval (expanded T) (x :> e) Empty.elim f →
          Semiformula.Eval (expanded T) ((x+1) :> e) Empty.elim f) →
        ∀ x, Semiformula.Eval (expanded T) (x :> e) Empty.elim f := by
  letI expV := expanded T
  change V ⊧ₘ _ ↔ _
  simp only [models_iff, inductionOf, Semiformula.eval_univClosure, LogicalConnective.HomClass.map_imply,
    Semiformula.eval_all, Semiformula.eval_rew]
  have r0 : ∀ e : Fin k → V,
      (Semiterm.val (expanded T) e Empty.elim ∘ ⇑(Rew.subst ((‘0’ : Semiterm L Empty k) :> fun i => #i)) ∘
        Semiterm.bvar) = (0 :> e) := by
    intro e; funext i; cases i using Fin.cases <;> simp
  have r1 : ∀ (e : Fin k → V) (x : V),
      (Semiterm.val (expanded T) (x :> e) Empty.elim ∘
        ⇑(Rew.subst ((‘!!(#0) + 1’ : Semiterm L Empty (k+1)) :> fun i : Fin k => #i.succ)) ∘
        Semiterm.bvar) = ((x+1) :> e) := by
    intro e x; funext i; cases i using Fin.cases <;> simp
  have emp : ∀ g : Empty → V, g = Empty.elim := fun g => funext fun i => i.elim
  simp only [r0, r1, emp]
  rfl

theorem models_inductionSentence (T : V → Prop) (p : BFormula (k+1)) :
    (expanded T).toStruc ⊧ inductionSentence p ↔
      ∀ e : Fin k → V, p.holds T (adjoin 0 (packV e)) →
        (∀ x, p.holds T (adjoin x (packV e)) → p.holds T (adjoin (x+1) (packV e))) →
        ∀ x, p.holds T (adjoin x (packV e)) := by
  rw [inductionSentence_eq, models_inductionOf]
  simp only [formulaEvalV, packV_cons]

theorem models_inductionSentenceRaw (T : V → Prop) (p : BFormula (k+1)) :
    (expanded T).toStruc ⊧ inductionSentenceRaw p ↔
      ∀ e : Fin k → V, p.holdsRaw T (adjoin 0 (packV e)) →
        (∀ x, p.holdsRaw T (adjoin x (packV e)) → p.holdsRaw T (adjoin (x+1) (packV e))) →
        ∀ x, p.holdsRaw T (adjoin x (packV e)) := by
  rw [inductionSentenceRaw, models_inductionOf]
  simp only [formulaRawEval, packV_cons]

theorem models_typing (T : V → Prop) :
    (expanded T).toStruc ⊧ typing ↔ ∀ e, T e → Sent e := by
  letI expV := expanded T
  change V ⊧ₘ _ ↔ _
  simp [models_iff, typing, Code.Sent]

theorem models_sndH (T : V → Prop) : (expanded T).toStruc ⊧ sndH ↔ SndH T := by
  letI expV := expanded T
  change V ⊧ₘ _ ↔ _
  simp [models_iff, sndH, SndH, HPr]

theorem models_propRefH (T : V → Prop) : (expanded T).toStruc ⊧ propRefH ↔ PropRefH T := by
  letI expV := expanded T
  change V ⊧ₘ _ ↔ _
  simp [models_iff, propRefH, PropRefH, HPr]

/-- The clauses hold in a model of `clauseSentence` (the original `extractLaws`,
without its fifth conjunct). -/
theorem extractClauses (T : V → Prop) (h : (expanded T).toStruc ⊧ clauseSentence) : Clauses T := by
  letI expV := expanded T
  change (V ⊧ₘ atomClause) ∧ (V ⊧ₘ negClause) ∧ (V ⊧ₘ conjClause) ∧ (V ⊧ₘ quantClause) at h
  obtain ⟨atC, neC, anC, quC⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [models_iff, expV, atomClause, eqGraph, valGraph,
      (Program.impl (V := V) (Program.byCode valueStep .arg .zero)).spec.iff] at atC
    intro l r hl hr
    exact atC l r _ _ _ hl hr rfl rfl rfl
  · simpa [models_iff, expV, negClause, (Program.impl (V := V) (Program.neg .arg)).spec.iff] using neC
  · simp [models_iff, expV, conjClause, conjGraph] at anC
    intro p q hp hq; exact anC p q _ hp hq rfl
  · simpa [models_iff, expV, quantClause, allGraph, instGraph, Program.allQ, Program.tag, Code.allQ]
      using quC

/-! ### Provability from all models -/

/-- Completeness for every theory containing `Cbase`: it proves `σ` if `σ` holds in
`(W, T)` for every model `W` of PA and every predicate `T` with the clauses whose
expansion satisfies the theory (the proof of the original `proveInU`). -/
theorem proveIn {Th : Theory L} (sub : Cbase ⊆ Th) (σ : Sentence L)
    (result : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (T : W → Prop),
      Clauses T → (expanded T).toStruc ⊧* Th → (expanded T).toStruc ⊧ σ) : Th ⊢ σ := by
  haveI : 𝗘𝗤 ⪯ Th := Entailment.WeakerThan.ofSubset (by
    intro x hx; exact sub (Or.inl (Or.inl hx)))
  apply complete
  apply consequence_iff_consequence.{_,0}.mp
  apply consequence_iff_eq.mpr
  intro M ne m eq hTh
  let W := Structure.Model L M
  have mw : W ⊧ₘ* Th := Structure.ElementaryEquiv.modelsTheory.mp hTh
  apply (Structure.ElementaryEquiv.models (M₁ := M) (M₂ := W)).mpr
  obtain ⟨T, e⟩ := presentation (W := W)
  change (inferInstance : Structure L W).toStruc ⊧ σ
  change ((inferInstance : Structure L W).toStruc ⊧* Th) at mw
  rw [e] at mw ⊢
  letI expW := expanded T
  change W ⊧ₘ* Th at mw
  have mc : W ⊧ₘ* Cbase := ModelsTheory.of_ss mw sub
  obtain ⟨⟨_, pa⟩, cls⟩ := ModelsTheory.add_iff.mp mc |>.imp_left ModelsTheory.add_iff.mp
  haveI : W ⊧ₘ* 𝗣𝗔 := Theory.modelsTheory_onTheory₁.mp pa
  exact result W T (extractClauses T (modelsTheory_iff.mp cls (Set.mem_singleton _))) mw

/-- Every axiom of `Th₁` provable in `Th₂` gives `Th₁ ⪯ Th₂`. -/
theorem weakerThan_of_axioms {Th₁ Th₂ : Theory L} (h : ∀ σ ∈ Th₁, Th₂ ⊢ σ) : Th₁ ⪯ Th₂ :=
  Entailment.WeakerThan.ofAxm! (fun hσ => h _ hσ)

/-! ### The model-level steps -/

section models
variable {W : Type} [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] {T : W → Prop}

/-- Bounded induction for `T_s` from the clauses and Hilbert `Snd` (forward direction). -/
theorem satisfies_inductionSentence (cl : Clauses T) (snd : SndH T) (p : BFormula (k+1)) :
    (expanded T).toStruc ⊧ inductionSentence p :=
  (models_inductionSentence T p).mpr fun e initial step =>
    boundedInductionH cl snd p (packV e) initial step

/-- Bounded induction for raw `T` from the clauses, typing and Hilbert `Snd`. With
typing, `T` and `T_s` agree, so raw and expanded atoms have the same reading. -/
theorem satisfies_inductionSentenceRaw (cl : Clauses T) (typ : ∀ e, T e → Sent e) (snd : SndH T)
    (p : BFormula (k+1)) : (expanded T).toStruc ⊧ inductionSentenceRaw p := by
  have agree : ∀ x, Ts T x ↔ T x := fun x => ⟨fun h => h.2, fun h => ⟨typ x h, h⟩⟩
  have read : ∀ e, p.holdsRaw T e ↔ p.holds T e := fun e =>
    ((holds_iff_holdsRaw T p e).trans (holdsRaw_congr agree p e)).symm
  refine (models_inductionSentenceRaw T p).mpr fun e initial step x => ?_
  simp only [read] at initial step ⊢
  exact boundedInductionH cl snd p (packV e) initial step x

/-- The `Θ`-instances of `IΔ₀(T_s)` in a model of the original induction sentences. -/
theorem thetaInduction_of_models (h : (expanded T).toStruc ⊧ inductionSentence thetaB) :
    ThetaInduction (Ts T) := by
  intro c d m B
  have := (models_inductionSentence T thetaB).mp h ![c, d, m, B]
  simp only [← thetaParams_eq, holds_iff_holdsRaw] at this
  exact this

/-- The `Θ`-instances of `IΔ₀(T)` in a model of the raw induction sentences. -/
theorem thetaInduction_of_modelsRaw (h : (expanded T).toStruc ⊧ inductionSentenceRaw thetaB) :
    ThetaInduction T := by
  intro c d m B
  have := (models_inductionSentenceRaw T thetaB).mp h ![c, d, m, B]
  simp only [← thetaParams_eq] at this
  exact this

end models

/-! ### The equivalences -/

theorem CInd_proves_propRefH : CInd ⊢ propRefH :=
  proveIn Cbase_sub_CInd _ fun _ _ _ T cl hm => (models_propRefH T).mpr <|
    propRefH_of_Ts cl (thetaInduction_of_models
      (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))

theorem CInd_proves_sndH : CInd ⊢ sndH :=
  proveIn Cbase_sub_CInd _ fun _ _ _ T cl hm => (models_sndH T).mpr <|
    (propRefH_of_Ts cl (thetaInduction_of_models
      (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))).sndH

theorem CSnd_proves_induction (p : BFormula (k+1)) : CSnd ⊢ inductionSentence p :=
  proveIn Cbase_sub_CSnd _ fun _ _ _ T cl hm =>
    satisfies_inductionSentence cl ((models_sndH T).mp
      (hm.models_set (Or.inr (Set.mem_singleton _)))) p

/-- Without typing: `C + Snd` and `C + IΔ₀(T_s)` have the same theorems. -/
theorem CSnd_equiv_CInd : CSnd ≊ CInd := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ (hσ | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CInd_proves_sndH
  · apply weakerThan_of_axioms
    rintro σ (hσ | ⟨⟨k, p⟩, rfl⟩)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · exact CSnd_proves_induction p

theorem CT0_proves_propRefH : CT0 ⊢ propRefH :=
  proveIn Cbase_sub_CT0 _ fun _ _ _ T cl hm => (models_propRefH T).mpr <|
    propRefH_of_induction cl (thetaInduction_of_modelsRaw
      (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))

theorem CT0_proves_sndH : CT0 ⊢ sndH :=
  proveIn Cbase_sub_CT0 _ fun _ _ _ T cl hm => (models_sndH T).mpr <|
    (propRefH_of_induction cl (thetaInduction_of_modelsRaw
      (hm.models_set (Or.inr ⟨⟨4, thetaB⟩, rfl⟩)))).sndH

theorem CTSnd_proves_inductionRaw (p : BFormula (k+1)) : CTSnd ⊢ inductionSentenceRaw p :=
  proveIn Cbase_sub_CTSnd _ fun _ _ _ T cl hm =>
    satisfies_inductionSentenceRaw cl
      ((models_typing T).mp (hm.models_set (Or.inl (Or.inr (Set.mem_singleton _)))))
      ((models_sndH T).mp (hm.models_set (Or.inr (Set.mem_singleton _)))) p

/-- Theorem 1 of the core proof, for the Hilbert calculus: `CT⁻_un + Snd` and
`CT_{0,un} = CT⁻_un + IΔ₀(T)` have the same theorems in the language with `T`. -/
theorem CTSnd_equiv_CT0 : CTSnd ≊ CT0 := by
  apply Entailment.Equiv.antisymm ⟨?_, ?_⟩
  · apply weakerThan_of_axioms
    rintro σ (hσ | hσ)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · rw [Set.mem_singleton_iff.mp hσ]; exact CT0_proves_sndH
  · apply weakerThan_of_axioms
    rintro σ (hσ | ⟨⟨k, p⟩, rfl⟩)
    · exact Entailment.by_axm _ (Or.inl hσ)
    · exact CTSnd_proves_inductionRaw p

end PropSnd.Hilbert.Object
