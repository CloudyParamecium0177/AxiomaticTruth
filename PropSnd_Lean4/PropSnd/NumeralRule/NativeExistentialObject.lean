import PropSnd.NumeralRule.NativeExistentialClauses
import PropSnd.NumeralRule.PositiveHistoryObject

/-! Paper IV §1 with literal primitive ∃. The tag 4⟪v,p⟫+3 binds v
and has the existential clause, not the universal clause. The sentence
test, substitution algorithms, simultaneous regularity, and raw bounded
induction scheme depend only on the binding positions, so are shared. -/
namespace PropSnd.NumeralRule.NativeExistential
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness Code PositiveHistory

def existsGraph : Semisentence ℒₒᵣ 3 :=
  binaryApp (.tag 3 (.pair (.fst .arg) (.snd .arg)))

def instanceGraph : Semisentence ℒₒᵣ 4 :=
  ternaryApp (.replace (.fst .arg) (.num (.fst (.snd .arg))) (.snd (.snd .arg)))

/-- Includes vacuous binding, internal matrices, and every internal numeral. -/
def existentialClause : Sentence L :=
  “∀ v p f, !(lift existsGraph) f v p → !(lift sentenceDef) f →
    (!tr f ↔ ∃ a g, !(lift instanceGraph) g v a p ∧ !tr g)”

def comp : Sentence L :=
  (atomClause ⋏ (negClause ⋏ (conjClause ⋏ existentialClause))) ⋏ regSentence

/-- The flag concerns only the optional axiom that truth vanishes off sentences. -/
def domain (typed : Bool) : Theory L := {σ | typed = true ∧ σ = typing}

def theory (typed : Bool) : Theory L := PAL + {comp} + inductionRaw + domain typed

def compPreimage (p : Program) : Sentence L := substT (preimageTruth p) comp

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] {T : V → Prop}

theorem models_existentialClause :
    (expanded T).toStruc ⊧ existentialClause ↔
      ∀ v p : V, Sent (existsCode v p) →
        (T (existsCode v p) ↔ ∃ a, T (replace v (num a) p)) := by
  letI expV := expanded T
  change V ⊧ₘ existentialClause ↔ _
  simp [models_iff,expV,existentialClause,existsGraph,instanceGraph,Program.tag,existsCode]

theorem models_comp :
    (expanded T).toStruc ⊧ comp ↔ ExistsClauses T ∧ Simul.Reg T := by
  change (((expanded T).toStruc ⊧ atomClause ∧ (expanded T).toStruc ⊧ negClause ∧
    (expanded T).toStruc ⊧ conjClause ∧ (expanded T).toStruc ⊧ existentialClause) ∧
    (expanded T).toStruc ⊧ regSentence) ↔ _
  rw [models_atomClause_iff,models_negClause_iff,models_conjClause_iff,
    models_existentialClause,models_regSentence]
  exact ⟨fun ⟨⟨a,n,c,q⟩,r⟩ => ⟨⟨⟨a,n,c⟩,q⟩,r⟩,
    fun ⟨h,r⟩ => ⟨⟨h.atom,h.neg,h.and,h.existsQ⟩,r⟩⟩

theorem models_theory (typed : Bool) :
    (expanded T).toStruc ⊧* theory typed ↔
      ExistsClauses T ∧ Simul.Reg T ∧ IDelta0 T ∧ (typed = true → Typing T) := by
  constructor
  · intro h
    obtain ⟨cl,rg⟩ := models_comp.mp (h.models_set (Or.inl (Or.inl (Or.inr (Set.mem_singleton _)))))
    have hi : (expanded T).toStruc ⊧* inductionRaw :=
      ⟨fun _ hσ => h.models_set (Or.inl (Or.inr hσ))⟩
    exact ⟨cl,rg,models_inductionRaw_iff.mp hi,
      fun ht => (models_typing T).mp (h.models_set (Or.inr ⟨ht,rfl⟩))⟩
  · rintro ⟨cl,rg,hi,ht⟩
    constructor
    rintro σ (((h | h) | h) | h)
    · exact (models_PAL_expanded T).models_set h
    · rw [Set.mem_singleton_iff.mp h]
      exact models_comp.mpr ⟨cl,rg⟩
    · exact (models_inductionRaw_iff.mpr hi).models_set h
    · rw [h.2]
      exact (models_typing T).mpr (ht h.1)

theorem models_compPreimage (p : Program) :
    (expanded T).toStruc ⊧ compPreimage p ↔
      ExistsClauses (fun s => T (p.eval s)) ∧ Simul.Reg (fun s => T (p.eval s)) := by
  rw [compPreimage,models_substT,predOf_preimageTruth,models_comp]

theorem proves_compPreimage (typed : Bool) (p : Program)
    (preserve : ∀ (W : Type) [ORingStructure W] [W ⊧ₘ* 𝗣𝗔] (U : W → Prop),
      (expanded U).toStruc ⊧* theory typed →
      (expanded fun s => U (p.eval s)).toStruc ⊧* theory typed) :
    theory typed ⊢ compPreimage p := by
  refine proveInPA (fun _ h => Or.inl (Or.inl (Or.inl h))) _ ?_
  intro W _ _ U hu
  have hs := (models_theory typed).mp (preserve W U hu)
  exact (models_compPreimage p).mpr ⟨hs.1,hs.2.1⟩

end PropSnd.NumeralRule.NativeExistential
