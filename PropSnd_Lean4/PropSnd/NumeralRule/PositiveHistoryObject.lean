import PropSnd.NumeralRule.PositiveHistoryRhoBoxCountermodel
import PropSnd.Hilbert.ObjectBase

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open Code
open scoped LO.FirstOrder.Arithmetic

/-- The literal object-language predicate (s \mapsto T(P(s))), with graph output first. -/
def preimageTruth (P : Program) : Semisentence L 1 :=
  “s. ∃ y, !(lift P.graph.val) y s ∧ !tr y”


open PropSnd.Witness
open PropSnd.NumeralRule.CountableWitness

theorem predOf_preimageTruth {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (P : Program) (T : V → Prop) :
    predOf T (preimageTruth P) = fun s => T (P.eval s) := by
  funext s
  apply propext
  unfold predOf preimageTruth
  simp [(Program.impl (V:=V) P).spec.iff]

/-- Paper IV's source theory, with the optional sentence-domain axiom. -/
def rigidityTheory : Theory L := CT0 + {regSentence}

/-- The exact claim (R_P), not pointwise standard truth equivalence. -/
def rigiditySentence (P : Program) : Sentence L :=
  “∀ s, !(lift sentenceDef) s → (!tr s ↔ !(preimageTruth P) s)”

def compositionalPreimage (P : Program) : Sentence L :=
  substT (preimageTruth P) (clauseSentence ⋏ regSentence)

theorem rigidity_sentence_iff {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (P : Program) (T : V → Prop) :
    (expanded T).toStruc ⊧ rigiditySentence P ↔
    ∀ s, Sent s → (T s ↔ T (P.eval s)) := by
  letI expV := expanded T
  change V ⊧ₘ rigiditySentence P ↔ _
  simp [rigiditySentence,models_iff,expV]
  change (∀ s : V, Sent s → (T s ↔ predOf T (preimageTruth P) s)) ↔ _
  rw [predOf_preimageTruth]

theorem models_rigidityTheory {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (T : V → Prop) :
    (expanded T).toStruc ⊧* rigidityTheory ↔
    (expanded T).toStruc ⊧* CT0 ∧ Simul.Reg T := by
  constructor
  · intro h
    exact ⟨⟨fun _ hσ => h.models_set (Or.inl hσ)⟩,
      models_regSentence.mp (h.models_set (Or.inr (Set.mem_singleton _)))⟩
  · rintro ⟨ct,rg⟩
    constructor
    intro σ h
    rcases h with h | h
    · exact ct.models_set h
    · have he : σ = regSentence := h
      rw [he]
      exact models_regSentence.mpr rg

theorem proves_compositionalPreimage (P : Program)
    (preserve : ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (T : V → Prop),
      (expanded T).toStruc ⊧* rigidityTheory →
      (expanded fun s => T (P.eval s)).toStruc ⊧* rigidityTheory) :
    rigidityTheory ⊢ compositionalPreimage P := by
  refine proveIn (Cbase_sub_CT0.trans Set.subset_union_left) _ ?_
  intro V _ _ T _ hT
  apply (models_substT _ _ _).mpr
  rw [predOf_preimageTruth]
  have ht := (models_rigidityTheory _).mp (preserve V T hT)
  constructor
  · exact ht.1.models_set (Cbase_sub_CT0 (Or.inr (Set.mem_singleton _)))
  · exact models_regSentence.mpr ht.2

theorem not_proves_rigiditySentence {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (P : Program) (T : V → Prop) (hT : (expanded T).toStruc ⊧* rigidityTheory)
    (s : V) (hs : Sent s) (yes : T s) (no : ¬ T (P.eval s)) :
    ¬ rigidityTheory ⊢ rigiditySentence P := by
  intro h
  exact no (((rigidity_sentence_iff P T).mp (sound! h hT)) s hs |>.mp yes)

/-- This is object PA provability of preservation of the sentence domain,
not a meta-level check solely on standard inputs. -/
def preservesSentenceCodes (P : Program) : Sentence ℒₒᵣ :=
  “∀ s y, !sentenceDef s → !P.graph y s → !sentenceDef y”

theorem rhoBox_paPreservesSentenceCodes (test : Program) :
    𝗣𝗔 ⊢ preservesSentenceCodes (rhoActual test descentMajorant) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simp [preservesSentenceCodes,models_iff,
    (Program.impl (V:=M) (rhoActual test descentMajorant)).spec.iff]
  intro s hs
  exact rhoActual_sent test descentMajorant hs

theorem rhoBox_fixes_nonsentence {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (test : Program) (s : V) (hs : ¬ Sent s) : (rhoActual test descentMajorant).eval s = s := by
  rw [rhoActual,Tags.retract_cases,if_neg (fun h => hs h.1)]

theorem rhoBox_proves_compositional_of_source_lob (test : Program)
    (lob : ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (U : V → Prop),
      (expanded U).toStruc ⊧* CT0 → Simul.Reg U →
      ∀ p z a : V, test.eval p = 1 → (∀ j < p, test.eval j ≠ 1) →
        CanonicalSignTable p z → U (signedPrefix p z) → U (vectorSigma p z 1) →
        (a+1)%2=0 → a+1≤p → InitialLob U p z a) :
    rigidityTheory ⊢ compositionalPreimage (rhoActual test descentMajorant) := by
  apply proves_compositionalPreimage
  intro V _ _ T hT
  obtain ⟨ct,rg⟩ := (models_rigidityTheory T).mp hT
  exact (models_rigidityTheory _).mpr (rhoBox_CT0REG_of_source_lob ct rg test (lob V T ct rg))

theorem rhoBox_not_proves_rigidity_of_lob {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] [Countable V]
    {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0) (test : Program)
    (p z : V) (hp : Nonstandard p) (hit : test.eval p = 1) (first : ∀ j < p, test.eval j ≠ 1)
    (chosen : CanonicalSignTable p z ∧ T (signedPrefix p z))
    (oddLob : ∀ a : ℕ, InitialLob T p z (a : V))
    (evenLob : ∀ U : V → Prop, (expanded U).toStruc ⊧* CT0 → Simul.Reg U →
      U (signedPrefix p z) → U (vectorSigma p z 1) →
      ∀ a, (a+1)%2 = 0 → a+1 ≤ p → InitialLob U p z a) :
    ¬ rigidityTheory ⊢ rigiditySentence (rhoActual test descentMajorant) := by
  obtain ⟨U,ctU,regU,_,_,yes,no⟩ :=
    countable_rhoBox_disagreement_from_lob ct test p z hp hit first chosen oddLob evenLob
  exact not_proves_rigiditySentence _ U ((models_rigidityTheory U).mpr ⟨ctU,regU⟩)
    _ (vectorSigma_sent p z 1) yes no

end PropSnd.NumeralRule.PositiveHistory
