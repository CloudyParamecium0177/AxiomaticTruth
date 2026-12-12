import PropSnd.Witness.EraseVacuousTruth

/-! The linewise Hilbert proof transformation of Appendix A. The output proof has
the same length as its input and the same earlier indices witness each modus ponens. -/
namespace PropSnd.Witness.EraseVacuous
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem erase_inst (s : Scheme) (r : Fin 4 → V) :
    erase (s.inst Code.conn r) = s.inst Code.conn (erase ∘ r) := by
  induction s with
  | var => rfl
  | not p ih => exact (erase_neg _).trans (congrArg Code.neg ih)
  | and p q ih jh => exact (erase_and _ _).trans (congrArg₂ Code.and ih jh)

private theorem erase_axiom {a : V} (h : IsAxiom a) : IsAxiom (erase a) := by
  obtain ⟨s, hs, t, rfl⟩ := h
  refine ⟨s, hs, tuple (erase ∘ comp t), ?_⟩
  simp only [Scheme.prog_eval, comp_tuple, erase_inst]

private def lineStep : Program := .call eraseProg (.entry .par .k)

def mapProg : Program := .table lineStep (.length .arg) .arg

noncomputable def mapLines (p : V) : V := mapProg.eval p

@[simp] theorem len_map (p : V) : len (mapLines p) = len p := by
  simp [mapLines, mapProg, table_eval, Program.len_tab]

theorem entry_map (p i : V) (h : i < len p) : nth (mapLines p) i = erase (nth p i) := by
  simp [mapLines, mapProg, table_eval, Program.tab_entry _ _ _ _ h,
    lineStep, Program.k, Program.par, erase]

private theorem map_nil : mapLines (0 : V) = 0 := by
  simp [mapLines, mapProg, table_eval, Program.tab]

/-- All internally finite proofs, including proofs with premises. -/
theorem mapProof {Γ p f : V} (h : HProof Γ p f) : HProof (mapLines Γ) (mapLines p) (erase f) := by
  obtain ⟨valid, k, hk, he⟩ := h
  constructor
  · intro i hi
    rw [len_map] at hi
    rw [entry_map _ _ hi]
    obtain ⟨ls, ax | prem | mp⟩ := valid i hi
    · exact ⟨(sent_erase _).mpr ls, Or.inl (erase_axiom ax)⟩
    · obtain ⟨j, hj, hj'⟩ := prem
      exact ⟨(sent_erase _).mpr ls, Or.inr (Or.inl ⟨j, by rwa [len_map], by rw [entry_map _ _ hj, hj']⟩)⟩
    · obtain ⟨j, hj, l, hl, hmp⟩ := mp
      refine ⟨(sent_erase _).mpr ls, Or.inr (Or.inr ⟨j, hj, l, hl, ?_⟩)⟩
      simp only [entry_map _ _ (hj.trans hi), entry_map _ _ (hl.trans hi), hmp]
      change erase (Code.neg (Code.and _ (Code.neg _))) = Code.neg (Code.and _ (Code.neg _))
      simp only [erase_neg, erase_and]
  · have hk' : k < len p := hk ▸ lt_add_one k
    exact ⟨k, by rwa [len_map], by rw [entry_map _ _ hk', he]⟩

def proofTranslationSentence : Sentence ℒₒᵣ :=
  “∀ p f, !hproofDef 0 p f → ∃ q g, !mapProg.graph q p ∧ !eraseProg.graph g f ∧ !hproofDef 0 q g”

/-- A single PA theorem asserts that the specified line program takes any internal
empty-premise proof to a proof of the erasure of its conclusion. -/
theorem paProofTranslation : 𝗣𝗔 ⊢ proofTranslationSentence := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simp only [proofTranslationSentence, models_iff]
  suffices h : ∀ p f : M, HProof 0 p f → HProof 0 (mapLines p) (erase f) by
    simpa [models_iff, proofTranslationSentence, (Program.impl (V := M) mapProg).spec.iff,
      (Program.impl (V := M) eraseProg).spec.iff, mapLines, erase, Program.eval] using h
  intro p f hp
  simpa only [map_nil] using mapProof hp

theorem sound {T : V → Prop} (h : SndH T) : SndH (truth T) := by
  rintro f hf ⟨p,hp⟩
  apply (truth_sent T hf).mpr
  exact h _ ((sent_erase _).mpr hf) ⟨_, by simpa only [map_nil] using mapProof hp⟩

end PropSnd.Witness.EraseVacuous
