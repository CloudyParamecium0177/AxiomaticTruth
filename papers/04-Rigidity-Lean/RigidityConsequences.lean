import PropSnd.Rigidity.SingleTest

/-!
# Arithmetic consequences of the single-test criterion

The model argument uses countable completeness for the expanded language
only in the two directions which need a different separating predicate.
The arithmetic axioms are an arbitrary set of sentences.
-/

namespace RigidityConsequences
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert.Object
open PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 500000

/-- Lift each member of the arithmetic theory into the truth language. -/
def arithmeticAdd (A : Theory L) (Γ : Theory ℒₒᵣ) : Theory L :=
  A + ((fun φ : Sentence ℒₒᵣ => lift φ) '' Γ)

/-- Four consequences, with the biconditional inside the proof sign
only in the last field. -/
structure Results (A : Theory L) (R N : Sentence L) : Prop where
  extensions : ∀ Γ : Theory ℒₒᵣ, (arithmeticAdd A Γ ⊢ R) ↔ (arithmeticAdd A Γ ⊢ N)
  positive : ∀ φ : Sentence ℒₒᵣ, (A + {R} ⊢ lift φ) ↔ (A ⊢ lift φ)
  negative : ∀ φ : Sentence ℒₒᵣ, (A + {∼R} ⊢ lift φ) ↔ (A + {∼N} ⊢ lift φ)
  internal : (A ⊢ R ⭤ N) ↔ (A ⊢ N)

private structure Conditions (A : Theory L) (R N : Sentence L) : Prop where
  pal : PAL ⊆ A
  unchanged : ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (T U : V → Prop),
    ((expanded T).toStruc ⊧ N) ↔ ((expanded U).toStruc ⊧ N)
  rigid : ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (T : V → Prop),
    (expanded T).toStruc ⊧ N → (expanded T).toStruc ⊧ R
  image : ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (T : V → Prop),
    (expanded T).toStruc ⊧* A → ∃ U : V → Prop,
      (expanded U).toStruc ⊧* A ∧ (expanded U).toStruc ⊧ R
  switch : ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] [Countable V] (T : V → Prop),
    (expanded T).toStruc ⊧* A → ¬ (expanded T).toStruc ⊧ N →
    ∃ U : V → Prop, (expanded U).toStruc ⊧* A ∧ ¬ (expanded U).toStruc ⊧ R

private def CountableRefutations : Prop :=
  ∀ {E : Theory L}, (𝗘𝗤 : Theory L) ⊆ E →
    ∀ σ : Sentence L, (¬ E ⊢ σ) →
    ∃ (M : Type) (_ : Structure L M) (_ : Nonempty M) (_ : Countable M),
      Structure.Eq L M ∧ M ⊧ₘ* E ∧ ¬ M ⊧ₘ σ

open private presentation from PropSnd.Arithmetic.Theory in
private theorem countable_proof (cm : CountableRefutations)
    {E : Theory L} (sub : PAL ⊆ E) (σ : Sentence L)
    (h : ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] [Countable V] (T : V → Prop),
      (expanded T).toStruc ⊧* E → (expanded T).toStruc ⊧ σ) : E ⊢ σ := by
  by_contra hn
  have eqs : (𝗘𝗤 : Theory L) ⊆ E := fun φ hφ => sub (Or.inl hφ)
  obtain ⟨M,st,ne,small,eqM,hM,noM⟩ := cm eqs σ hn
  letI : Structure L M := st
  letI : Nonempty M := ne
  letI : Countable M := small
  letI : Structure.Eq L M := eqM
  let V := Structure.Model L M
  haveI : Countable V := Function.Injective.countable (f := Structure.Model.intro)
    (by intro a b h; cases a; cases b; cases h; rfl)
  have hV : V ⊧ₘ* E := Structure.ElementaryEquiv.modelsTheory.mp hM
  have noV : ¬ V ⊧ₘ σ := fun hs =>
    noM ((Structure.ElementaryEquiv.models (M₁ := M) (M₂ := V)).mpr hs)
  obtain ⟨T,e⟩ := presentation (W:=V)
  change ((inferInstance : Structure L V).toStruc ⊧* E) at hV
  change ¬ ((inferInstance : Structure L V).toStruc ⊧ σ) at noV
  rw [e] at hV noV
  letI expV := expanded T
  change V ⊧ₘ* E at hV
  have mc : V ⊧ₘ* PAL := ModelsTheory.of_ss hV sub
  haveI : V ⊧ₘ* 𝗣𝗔 := Theory.modelsTheory_onTheory₁.mp (ModelsTheory.add_iff.mp mc).2
  exact noV (h V T hV)

section Reading
variable {V : Type} [ORingStructure V]
variable {A : Theory L} {T : V → Prop}

private theorem amendment (σ : Sentence L) :
    (expanded T).toStruc ⊧* (A + {σ}) ↔
      (expanded T).toStruc ⊧* A ∧ (expanded T).toStruc ⊧ σ := by
  constructor
  · intro h
    exact ⟨⟨fun _ hx => h.models_set (Or.inl hx)⟩,h.models_set (Or.inr rfl)⟩
  · rintro ⟨h,m⟩
    constructor
    rintro φ (hφ|hφ)
    · exact h.models_set hφ
    · rw [Set.mem_singleton_iff.mp hφ]
      exact m

private theorem reading (Γ : Theory ℒₒᵣ) :
    (expanded T).toStruc ⊧* arithmeticAdd A Γ ↔
     (expanded T).toStruc ⊧* A ∧ ∀ φ ∈ Γ, V ⊧ₘ φ := by
  constructor
  · intro h
    refine ⟨⟨fun _ hx => h.models_set (Or.inl hx)⟩,?_⟩
    intro φ hφ
    exact (models_lift T φ).mp (h.models_set (Or.inr ⟨φ,hφ,rfl⟩))
  · rintro ⟨h,m⟩
    constructor
    rintro φ (hφ|⟨ψ,hψ,rfl⟩)
    · exact h.models_set hφ
    · exact (models_lift T ψ).mpr (m ψ hψ)

end Reading

private theorem from_conditions (cm : CountableRefutations) {A : Theory L}
    {R N : Sentence L} (c : Conditions A R N) : Results A R N := by
  constructor
  · intro Γ
    have sub : PAL ⊆ arithmeticAdd A Γ := fun φ hφ => Or.inl (c.pal hφ)
    constructor
    · intro h
      refine countable_proof cm sub _ ?_
      intro V _ _ _ T ht
      by_contra hn
      obtain ⟨hT,hΓ⟩ := (reading Γ).mp ht
      obtain ⟨U,hU,no⟩ := c.switch V T hT hn
      exact no (sound! h ((reading Γ).mpr ⟨hU,hΓ⟩))
    · intro h
      refine proveInPA sub _ ?_
      intro V _ _ T ht
      exact c.rigid V T (sound! h ht)
  · intro φ
    constructor
    · intro h
      refine proveInPA c.pal _ ?_
      intro V _ _ T ht
      obtain ⟨U,hU,yes⟩ := c.image V T ht
      have hφ := sound! h ((amendment R).mpr ⟨hU,yes⟩)
      exact (models_lift T φ).mpr ((models_lift U φ).mp hφ)
    · intro h
      refine proveInPA (fun _ hφ => Or.inl (c.pal hφ)) _ ?_
      intro V _ _ T ht
      exact sound! h ((amendment R).mp ht).1
  · intro φ
    constructor
    · intro h
      refine countable_proof cm (fun _ hφ => Or.inl (c.pal hφ)) _ ?_
      intro V _ _ _ T ht
      obtain ⟨hT,no⟩ := (amendment (∼N)).mp ht
      obtain ⟨U,hU,noU⟩ := c.switch V T hT (Semantics.Not.models_not.mp no)
      have hφ := sound! h ((amendment (∼R)).mpr ⟨hU,Semantics.Not.models_not.mpr noU⟩)
      exact (models_lift T φ).mpr ((models_lift U φ).mp hφ)
    · intro h
      refine proveInPA (fun _ hφ => Or.inl (c.pal hφ)) _ ?_
      intro V _ _ T ht
      obtain ⟨hT,no⟩ := (amendment (∼R)).mp ht
      have hn := mt (c.rigid V T) (Semantics.Not.models_not.mp no)
      exact sound! h ((amendment (∼N)).mpr ⟨hT,Semantics.Not.models_not.mpr hn⟩)
  · constructor
    · intro h
      refine proveInPA c.pal _ ?_
      intro V _ _ T ht
      obtain ⟨U,hU,yes⟩ := c.image V T ht
      exact (c.unchanged V T U).mpr ((Semantics.models_iff.mp (sound! h hU)).mp yes)
    · intro h
      refine proveInPA c.pal _ ?_
      intro V _ _ T ht
      have hn := sound! h ht
      exact Semantics.models_iff.mpr ⟨fun _ => hn,c.rigid V T⟩

open PropSnd.NumeralRule PropSnd.NumeralRule.PositiveHistory
open PropSnd.NumeralRule.NativeExistential PropSnd.Rigidity.SingleTest

/-- Corollary 6. The standard-input hypothesis is external.
Both settings of the optional sentence-domain axiom are allowed. -/
theorem corollary_six (test : Program) (std : ∀ n : ℕ, test.eval n ≠ 1) (typed : Bool) :
    Results (theory typed) (rigiditySentence (transform test)) (cutoffNoHit test) := by
  refine from_conditions (@countable_countermodel_eq) ?_
  constructor
  · exact fun _ h => Or.inl (Or.inl (Or.inl h))
  · intro V _ _ T U
    exact (cutoffNoHit_iff T test).trans (cutoffNoHit_iff U test).symm
  · intro V _ _ T hn
    have no := (cutoffNoHit_iff T test).mp hn
    refine (rigidity_sentence_iff _ _).mpr ?_
    intro s _
    rw [fixed_of_no_hit test no]
  · intro V _ _ T hT
    refine ⟨fun s => T ((transform test).eval s),preserves test typed hT,?_⟩
    refine (rigidity_sentence_iff _ _).mpr ?_
    intro s _
    rw [PropSnd.Rigidity.SingleTest.idempotent test s]
  · intro V _ _ _ T hT hn
    have h := (models_universal typed).mp (to_universal typed hT)
    have ct := NativeExpanded.trim_model (NativeExpanded.untyped_model.mpr ⟨h.1,h.2.2.1⟩)
    have hit : ∃ j : V, test.eval j = 1 := by
      by_contra! none
      exact hn ((cutoffNoHit_iff T test).mpr none)
    obtain ⟨U,hu,_,_,e,he,_,pos,neg⟩ :=
      (carrier_iff (V:=V) test std).mpr ⟨⟨_,ct⟩,hit⟩
    refine ⟨U,(hu typed).1,?_⟩
    intro hr
    exact neg (((rigidity_sentence_iff _ U).mp hr e he).mp pos)

end
end RigidityConsequences
