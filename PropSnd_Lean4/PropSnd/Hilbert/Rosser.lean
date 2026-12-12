import PropSnd.Hilbert.RosserLaws
import PropSnd.Hilbert.Rules
import PropSnd.Hilbert.Completeness
import PropSnd.Hilbert.ObjectBase

/-! Pure Rosser propositional proofs. Each line is a legal sentence and is
one of the three original schemes, an input premise, or a modus ponens step.
The list and its length belong to the arithmetic model. -/

namespace PropSnd.Hilbert.Rosser
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert.Object
open Code Complete

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def AxiomInstance (a : V) : Prop := ∃ s ∈ Scheme.base, ∃ t : V, a = (Scheme.prog s).eval t
def Line (Γ p i a : V) : Prop := AxiomInstance a ∨ IsPremise Γ a ∨ IsMP p i a
def Valid (Γ p : V) : Prop := ∀ i < len p, Sent (nth p i) ∧ Line Γ p i (nth p i)
def Proof (Γ p f : V) : Prop := Valid Γ p ∧ Ends p f
def Provable (Γ f : V) : Prop := ∃ p, Proof Γ p f

def lineFormula : Semisentence ℒₒᵣ 4 :=
  “a g p i. !sentenceDef a ∧ (!(axiomDef Scheme.base) a ∨ !premiseDef a g ∨ !mpDef a p i)”

def validFormula : Semisentence ℒₒᵣ 2 :=
  “g p. ∀ n, !lenDef n p → ∀ i < n, ∀ a, !nthDef a p i → !lineFormula a g p i”

def proofFormula : Semisentence ℒₒᵣ 3 := “g p f. !validFormula g p ∧ !endsDef p f”

@[simp] theorem eval_line (v : Fin 4 → V) :
    Semiformula.Evalbm V v lineFormula ↔ Sent (v 0) ∧ Line (v 1) (v 2) (v 3) (v 0) := by
  simp [lineFormula, Line, AxiomInstance, eval_axiomDef]

@[simp] theorem eval_valid (v : Fin 2 → V) :
    Semiformula.Evalbm V v validFormula ↔ Valid (v 0) (v 1) := by simp [validFormula,Valid]

@[simp] theorem eval_proof (v : Fin 3 → V) :
    Semiformula.Evalbm V v proofFormula ↔ Proof (v 0) (v 1) (v 2) := by simp [proofFormula,Proof]

instance : Language.DefinableRel ℒₒᵣ (Provable (V := V)) :=
  (show DefinedRel (Provable (V := V)) (“g f. ∃ p, !proofFormula g p f” : Semisentence ℒₒᵣ 2)
    from ⟨by intro v; simp [Provable]⟩).to_definable

/-- A pure proof is accepted verbatim by the extended calculus. -/
theorem to_hproof {Γ p f : V} (h : Proof Γ p f) : HProof Γ p f := by
  refine ⟨fun i hi => ?_, h.2⟩
  obtain ⟨s, ax | other⟩ := h.1 i hi
  · obtain ⟨pat, hpat, r, hr⟩ := ax
    exact ⟨s, .inl ⟨pat, List.mem_append_left _ hpat, r, hr⟩⟩
  · exact ⟨s, .inr other⟩

/-- PA verifies the same code translation for arbitrary internal premise and proof lists. -/
theorem pa_translation :
    𝗣𝗔 ⊢ (“∀ g p f, !proofFormula g p f → !hproofDef g p f” : Sentence ℒₒᵣ) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simpa [models_iff] using (fun (g p f : M) => to_hproof (Γ := g) (p := p) (f := f))

/-- Empty-premise pure provability implies truth on every internal Boolean assignment. -/
theorem valid_of_pure {f : V} (h : Provable 0 f) : ValProp f :=
  valProp_of_hpr ⟨_, to_hproof h.choose_spec⟩

def snd : Sentence L :=
  “∀ f, !(lift sentenceDef) f → (∃ p, !(lift proofFormula) 0 p f) → !tr f”

/-- A soundness axiom for the extended calculus entails pure Rosser soundness. -/
theorem snd_of_extended : PAL + {sndH} ⊢ snd := by
  apply proveInPA Set.subset_union_left
  intro M _ _ T h
  letI expM := expanded T
  change M ⊧ₘ* (PAL + {sndH}) at h
  have m := (models_sndH T).mp (modelsTheory_iff.mp (ModelsTheory.add_iff.mp h).2 (Set.mem_singleton _))
  change M ⊧ₘ snd
  simp [snd, models_iff, expM]
  exact fun f sf p hp => m f sf ⟨p, to_hproof hp⟩


private theorem move {Γ p q i k a : V}
    (h : ∀ j < i, nth q (k+j) = nth p j) : Line Γ p i a → Line Γ q (k+i) a := by
  rintro (ax | prem | ⟨j, hj, l, hl, hm⟩)
  · exact .inl ax
  · exact .inr (.inl prem)
  · exact .inr (.inr ⟨k+j, by simpa, k+l, by simpa, by rw [h _ hl,h _ hj,hm]⟩)

private theorem copyLine {Γ p q i a : V} (h : ∀ j < i, nth q j = nth p j) :
    Line Γ p i a → Line Γ q i a := by simpa using move (k := 0) (Γ := Γ) (a := a) (by simpa using h)

private theorem snoc_valid {Γ p a : V} (h : Valid Γ p) (sa : Sent a) (ja : Line Γ p (len p) a) :
    Valid Γ (concat p a) := by
  intro i hi
  rw [len_concat, lt_succ_iff_le] at hi
  have keep : ∀ j < i, nth (concat p a) j = nth p j :=
    fun j hj => concat_nth_lt _ _ (lt_of_lt_of_le hj hi)
  rcases lt_or_eq_of_le hi with lt | rfl
  · rw [concat_nth_lt _ _ lt]
    exact ⟨(h i lt).1, copyLine keep (h i lt).2⟩
  · rw [concat_nth_len]
    exact ⟨sa, copyLine keep ja⟩

private theorem append_valid {Γ p s : V} (hp : Valid Γ p) (hs : Valid Γ s) :
    Valid Γ (appendPart p s (len s)) := by
  intro i hi
  rw [len_append] at hi
  rcases lt_or_ge i (len p) with lt | le
  · rw [appendPart_left _ _ _ _ lt]
    exact ⟨(hp i lt).1, copyLine (fun j hj => appendPart_left _ _ _ _ (hj.trans lt)) (hp i lt).2⟩
  · let j := i - len p
    have e : len p + j = i := add_tsub_cancel_of_le le
    have hj : j < len s := by simpa [← e] using hi
    rw [←e, appendPart_right _ _ _ _ hj]
    exact ⟨(hs _ hj).1, move (fun l hl => appendPart_right _ _ _ _ (hl.trans hj)) (hs _ hj).2⟩

private theorem singleton_proof {Γ a : V} (ha : Line Γ 0 0 a) (sa : Sent a) :
    Provable Γ a :=
  ⟨concat 0 a, snoc_valid (by intro i hi; simp at hi) sa (by simpa using ha),
    len 0, len_concat 0 _, concat_nth_len _ _⟩

theorem of_base {Γ : V} {s : Scheme} (hs : s ∈ Scheme.base) (r : Fin 4 → V)
    (hr : ∀ i, Sent (r i)) : Provable Γ (s.inst Code.conn r) :=
  singleton_proof (.inl ⟨s,hs,tuple r,by rw [Scheme.prog_eval, comp_tuple]⟩) (sent_inst _ _ hr)

theorem premise {Γ a : V} (ha : IsPremise Γ a) (sa : Sent a) : Provable Γ a :=
  singleton_proof (.inr (.inl ha)) sa

theorem mp {Γ a b : V} (h : Provable Γ (imp a b)) (k : Provable Γ a) : Provable Γ b := by
  obtain ⟨p, vp, i, hp, ei⟩ := h
  obtain ⟨q, vq, j, hq, ej⟩ := k
  have ip : i < len p := by simp [hp]
  have jq : j < len q := by simp [hq]
  have sb := ((sent_imp_iff a b).mp (ei ▸ (vp i ip).1)).2
  let block := appendPart p q (len q)
  have hi : i < len block := by simpa [block] using lt_of_lt_of_le ip (le_self_add : len p ≤ len p + len q)
  have hj : len p+j < len block := by simpa [block] using jq
  refine ⟨concat block b, snoc_valid (append_valid vp vq) sb (.inr (.inr ⟨_, hj, _, hi, ?_⟩)),
    len block, len_concat _ _, concat_nth_len _ _⟩
  rw [appendPart_left p q _ i ip, appendPart_right p q _ j jq, ei, ej]

/-- Reduction of the reverse translation to the fixed extra schemes. It
also explains why the identity map on proofs works only in the forward direction. -/
theorem of_hpr_of_convenient {Γ f : V}
    (derive : ∀ s ∈ Scheme.convenient, ∀ t : V, Sent (s.prog.eval t) → Provable Γ (s.prog.eval t))
    (h : HPr Γ f) : Provable Γ f := by
  obtain ⟨p,vp,last,hl,he⟩ := h
  have line (i : V) : i < len p → Provable Γ (nth p i) := by
    induction i using paStrong
    · arith_def
    rename_i i ih
    intro hi
    obtain ⟨sa, (⟨s,hs,t,eq⟩ | prem | ⟨j,hj,l,hl',hm⟩)⟩ := vp i hi
    · rw [eq] at sa ⊢
      rcases List.mem_append.mp hs with hb | hc
      · exact singleton_proof (.inl ⟨s,hb,t,rfl⟩) sa
      · exact derive s hc t sa
    · exact premise prem sa
    · exact mp (hm ▸ ih l hl' (hl'.trans hi)) (ih j hj (hj.trans hi))
  exact he ▸ line last (by simp [hl])


private abbrev Legal (V : Type*) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := {x : V // Sent x}

private noncomputable def basis (Γ : V) : Basis (Legal V) where
  N a := ⟨Code.neg a, sentNeg _ a.2⟩
  K a b := ⟨Code.and a b, sentAnd _ _ a.2 b.2⟩
  P a := Provable Γ a.val
  r1 a := of_base (s := Scheme.rosser₁) (by simp [Scheme.base]) ![a.val, 0, 0, 0]
    (sent_params a.2 sent_zero sent_zero sent_zero)
  r2 a b := of_base (s := Scheme.rosser₂) (by simp [Scheme.base]) ![a.val,b.val,0,0]
    (sent_params a.2 b.2 sent_zero sent_zero)
  r3 a b c := of_base (s := Scheme.rosser₃) (by simp [Scheme.base]) ![a.val,b.val,c.val,0]
    (sent_params a.2 b.2 c.2 sent_zero)
  mp _ _ := mp

open Classical in
private noncomputable def name (a : V) : Legal V := if h : Sent a then ⟨a,h⟩ else ⟨0,sent_zero⟩

/-- Closing unused parameter positions does not change any legal instance. -/
private theorem legal_instance (Γ : V) (s : Scheme) (r : Fin 4 → V)
    (h : Sent (s.inst Code.conn r)) :
    letI := basis Γ
    (s.inst ⟨Basis.N,Basis.K⟩ (name ∘ r)).val = s.inst Code.conn r := by
  letI := basis Γ
  induction s with
  | var i =>
    change Sent (r i) at h
    change (name (r i)).val = r i
    simp [name, h]
  | not p ih =>
    change Code.neg _ = Code.neg _
    exact congrArg Code.neg (ih ((sent_neg_iff _).mp h))
  | and p q hp hq =>
    obtain ⟨sp,sq⟩ := (sent_and_iff _ _).mp h
    change Code.and _ _ = Code.and _ _
    rw [hp sp,hq sq]

/-- A fixed tautological pattern has a pure Rosser proof on every legal substitution,
including substitutions by nonstandard sentence codes. -/
theorem pattern {Γ : V} (s : Scheme) (r : Fin 4 → V) (hf : Sent (s.inst Code.conn r))
    (valid : ∀ v, s.val v = true) : Provable Γ (s.inst Code.conn r) := by
  letI := basis Γ
  have h := Laws.tautology s (name ∘ r) valid
  change Provable Γ _ at h
  exact legal_instance Γ s r hf ▸ h

theorem iff_hpr (Γ f : V) : Provable Γ f ↔ HPr Γ f := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,to_hproof hp⟩
  · apply of_hpr_of_convenient
    intro s hs t ht
    rw [Scheme.prog_eval] at ht ⊢
    exact pattern s _ ht (Scheme.tautology (List.mem_append_right _ hs))

/-- PA proves equality of the two provability predicates on all internal inputs. -/
theorem pa_equivalence :
    𝗣𝗔 ⊢ (“∀ g f, (∃ p, !proofFormula g p f) ↔ ∃ p, !hproofDef g p f” : Sentence ℒₒᵣ) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simpa [models_iff] using (iff_hpr (V := M))

/-- Internal truth-table validity in Appendix B for the three-scheme presentation. -/
theorem pa_completeness :
    𝗣𝗔 ⊢ (“∀ f, !sentenceDef f → (!valPropDef f ↔ ∃ p, !proofFormula 0 p f)” : Sentence ℒₒᵣ) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff]
  intro f sf
  exact (appendixB sf).trans (iff_hpr (V := M) 0 f).symm

private theorem read_snd (T : V → Prop) : (expanded T).toStruc ⊧ snd ↔ SndH T := by
  letI expV := expanded T
  change V ⊧ₘ snd ↔ _
  simp [snd, models_iff, expV, SndH, ← iff_hpr, Provable]

/-- PropSnd for the three original schemes yields bounded induction on Tₛ. -/
theorem proves_induction (p : BFormula (k+1)) : Cbase + {snd} ⊢ inductionSentence p := by
  apply proveIn Set.subset_union_left
  intro M _ _ T cl hm
  letI expM := expanded T
  change M ⊧ₘ* (Cbase + {snd}) at hm
  have hs := modelsTheory_iff.mp (ModelsTheory.add_iff.mp hm).2 (Set.mem_singleton _)
  exact satisfies_inductionSentence cl ((read_snd T).mp hs) p

end PropSnd.Hilbert.Rosser
