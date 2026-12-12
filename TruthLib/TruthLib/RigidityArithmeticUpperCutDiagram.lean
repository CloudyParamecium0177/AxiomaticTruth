import TruthLib.RigidityArithmeticUpperRelative
import TruthLib.RigidityArithmeticUpperCutLanguage

/-! Literally preserve old native arithmetic sentence codes when adding
the cutoff and satisfaction symbols in the second §5.6 language. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem oldFunc {k f : M} (h : (ℒₒᵣ).IsFunc k f) : L.IsFunc k f := by
  simp [Language.IsFunc,Language.isFunc,Language.LORDefinable.func] at h ⊢
  tauto

private theorem oldRel {k r : M} (h : (ℒₒᵣ).IsRel k r) : L.IsRel k r := by
  simp [Language.IsRel,Language.isRel,Language.LORDefinable.rel] at h ⊢
  tauto

private theorem termVec_transfer {n k v : M}
    (h : IsSemitermVec ℒₒᵣ k n v)
    (hv : ∀ i < k, IsSemiterm L n v.[i] ∧ termShift L v.[i] = termShift ℒₒᵣ v.[i]) :
    IsSemitermVec L k n v ∧ termShiftVec L k v = termShiftVec ℒₒᵣ k v := by
  have ht : IsSemitermVec L k n v := IsSemitermVec.iff.mpr ⟨h.lh,fun i hi => (hv i hi).1⟩
  refine ⟨ht, nth_ext (by simp [ht.isUTerm,h.isUTerm]) ?_⟩
  intro i hi
  have hi' : i < k := by simpa [ht.isUTerm] using hi
  simp [ht.isUTerm,h.isUTerm,hi',(hv i hi').2]

theorem old_term {n t : M} (ht : IsSemiterm ℒₒᵣ n t) :
    IsSemiterm L n t ∧ termShift L t = termShift ℒₒᵣ t := by
  apply IsSemiterm.sigma1_induction (L := ℒₒᵣ)
    (P := fun t => IsSemiterm L n t ∧ termShift L t = termShift ℒₒᵣ t)
    (by definability) ?_ ?_ ?_ _ ht
  · simp +contextual
  · simp
  · intro k f v hf hv ih
    obtain ⟨hw,he⟩ := termVec_transfer hv ih
    simp [oldFunc hf,hf,hw,hw.isUTerm,hv.isUTerm,he]

theorem old_formula {n p : M} (hp : IsSemiformula ℒₒᵣ n p) :
    IsSemiformula L n p ∧ shift L p = shift ℒₒᵣ p := by
  apply IsSemiformula.sigma1_structural_induction (L := ℒₒᵣ)
    (P := fun n p => IsSemiformula L n p ∧ shift L p = shift ℒₒᵣ p)
    (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n k r v hr hv
    obtain ⟨hw,he⟩ := termVec_transfer hv (fun i hi => old_term (hv.nth hi))
    simp [oldRel hr,hr,hw,hw.isUTerm,hv.isUTerm,he]
  · intro n k r v hr hv
    obtain ⟨hw,he⟩ := termVec_transfer hv (fun i hi => old_term (hv.nth hi))
    simp [oldRel hr,hr,hw,hw.isUTerm,hv.isUTerm,he]
  · simp
  · simp
  · intro n p q hp hq ihp ihq
    simp [ihp.1,ihq.1,hp.isUFormula,hq.isUFormula,ihp.1.isUFormula,ihq.1.isUFormula,ihp.2,ihq.2]
  · intro n p q hp hq ihp ihq
    simp [ihp.1,ihq.1,hp.isUFormula,hq.isUFormula,ihp.1.isUFormula,ihq.1.isUFormula,ihp.2,ihq.2]
  · intro n p hp ih
    simp [ih.1,ih.1.isUFormula,hp.isUFormula,ih.2]
  · intro n p hp ih
    simp [ih.1,ih.1.isUFormula,hp.isUFormula,ih.2]

theorem old_sentence {p : M} (hp : (ℒₒᵣ).IsSentence p) : L.IsSentence p :=
  Language.IsSemisentence.of_shift_eq (old_formula hp.1).1
    ((old_formula hp.1).2.trans hp.shift_eq)

/-- Literal relative axiom predicate: in addition to the named
elementary diagram and the specified CS/GR axiom family, it admits all
old true arithmetic sentences and exactly the native cutoff family.
The input CS/GR and diagram classifiers are not supplied by this
definition. -/
def prolongationAxiom (scope : M → Prop) (S : M → M → Prop)
    (elementaryDiagram csGr : M → Prop) (p : M) : Prop :=
  oldDiagram (L := ℒₒᵣ) scope S p ∨
    (L.IsSentence p ∧ (elementaryDiagram p ∨ csGr p)) ∨ aboveOldAxiom p

theorem prolongationAxiom_sentential {scope : M → Prop} {S : M → M → Prop}
    {D C : M → Prop} {p : M} (h : prolongationAxiom scope S D C p) : L.IsSentence p := by
  rcases h with h | ⟨h,_⟩ | h
  · exact old_sentence h.1
  · exact h
  · obtain ⟨a,rfl⟩ := (aboveOldAxiom_iff p).mp h
    exact aboveOld_sentence a

theorem old_diagram_admitted {scope : M → Prop} {S : M → M → Prop}
    {D C : M → Prop} {p : M} (h : oldDiagram (L := ℒₒᵣ) scope S p) :
    prolongationAxiom scope S D C p := Or.inl h

theorem bound_axiom_admitted (scope : M → Prop) (S : M → M → Prop)
    (D C : M → Prop) (a : M) : prolongationAxiom scope S D C (aboveOld a) :=
  Or.inr (Or.inr ⟨a,lt_aboveOld a,rfl⟩)

end TruthLib.RigidityArithmeticUpper.CutLanguage
