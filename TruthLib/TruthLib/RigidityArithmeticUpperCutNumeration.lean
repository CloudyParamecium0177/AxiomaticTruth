import TruthLib.RigidityArithmeticUpperCutQuotes
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-! Reuse the exact arithmetic axiom checker, interpreted at the same
codes in the enlarged language and restricted only to its sentences. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable (T : ArithmeticTheory) [T.Δ₁]

noncomputable def cutLift : Theory L :=
  {q | ℕ ⊧/![(⌜q⌝ : ℕ)] T.Δ₁ch.val}

noncomputable instance : (cutLift T).Δ₁ where
  ch := T.Δ₁ch ⋏ Arithmetic.Bootstrapping.isSentence L
  mem_iff φ := by
    simp only [Bounding.HierarchySymbol.Semiformula.val_and, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq]
    constructor
    · intro h
      have hs : L.IsSentence (⌜φ⌝ : ℕ) :=
        (Arithmetic.Bootstrapping.isSentence_sigma_iff _).mp h.2
      obtain ⟨σ,hσ⟩ := Language.IsSemisentence.sound hs
      have he : φ = (σ : Proposition L) := by
        apply (Semiformula.quote_inj_iff (V := ℕ)).mp
        exact hσ.symm
      exact ⟨σ, by simpa [cutLift,←hσ] using h.1,he⟩
    · rintro ⟨σ,hσ,rfl⟩
      exact ⟨hσ,(Arithmetic.Bootstrapping.isSentence_sigma_iff _).mpr (.quote σ)⟩
  isDelta1 :=
    Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
      (fun V _ _ ↦
        Bounding.HierarchySymbol.Semiformula.ProperOn.and (by simp)
          Language.IsSentence.defined.proper)

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem cutLift_mem_iff {p : M} :
    p ∈ (cutLift T).Δ₁Class ↔ p ∈ T.Δ₁Class ∧ L.IsSentence p := by
  change (M ⊧/![p] (T.Δ₁ch ⋏ Arithmetic.Bootstrapping.isSentence L).val) ↔
    (M ⊧/![p] T.Δ₁ch.val) ∧ L.IsSentence p
  simp

theorem cutLift_exact [Theory.Δ₁.Sentential T] {p : M} :
    p ∈ (cutLift T).Δ₁Class ↔ p ∈ T.Δ₁Class := by
  rw [cutLift_mem_iff]
  exact ⟨And.left,fun h => ⟨h,old_sentence ((Theory.Δ₁.Sentential.forall_isSentence T) p h)⟩⟩

theorem cutLift_exact_of_sentential
    (hT : ∀ p ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence p) {p : M} :
    p ∈ (cutLift T).Δ₁Class ↔ p ∈ T.Δ₁Class := by
  rw [cutLift_mem_iff]
  exact ⟨And.left,fun h => ⟨h,old_sentence (hT p h)⟩⟩

noncomputable instance : L.Finite where
  func := by
    classical
    letI : Fintype ((k : ℕ) × (ℒₒᵣ).Func k) := Language.Finite.func
    let f : (((k : ℕ) × (ℒₒᵣ).Func k) ⊕ Unit) → ((k : ℕ) × L.Func k)
      | .inl ⟨k,g⟩ => ⟨k,.inl g⟩
      | .inr _ => ⟨0,.inr .cutoff⟩
    apply Fintype.ofSurjective f
    rintro ⟨k,g | g⟩
    · exact ⟨.inl ⟨k,g⟩,rfl⟩
    · cases g; exact ⟨.inr (),rfl⟩
  rel := by
    classical
    letI : Fintype ((k : ℕ) × (ℒₒᵣ).Rel k) := Language.Finite.rel
    let f : (((k : ℕ) × (ℒₒᵣ).Rel k) ⊕ Unit) → ((k : ℕ) × L.Rel k)
      | .inl ⟨k,g⟩ => ⟨k,.inl g⟩
      | .inr _ => ⟨2,.inr .sat⟩
    apply Fintype.ofSurjective f
    rintro ⟨k,g | g⟩
    · exact ⟨.inl ⟨k,g⟩,rfl⟩
    · cases g; exact ⟨.inr (),rfl⟩

@[instance_reducible] private noncomputable def cutEqNumeration : (𝗘𝗤 L).Δ₁ :=
  Theory.Δ₁.ofFinite _ (Theory.Eq.finite (L := L))

noncomputable instance : (𝗘𝗤 L).Δ₁ :=
  Theory.Δ₁.sentential _ cutEqNumeration

instance : Theory.Δ₁.Sentential (𝗘𝗤 L) := inferInstanceAs
  (@Theory.Δ₁.Sentential L _ _ (𝗘𝗤 L) (Theory.Δ₁.sentential _ cutEqNumeration))

noncomputable def cutBase : Theory L := cutLift T ∪ 𝗘𝗤 L

noncomputable instance : (cutBase T).Δ₁ :=
  inferInstanceAs ((cutLift T ∪ 𝗘𝗤 L).Δ₁)

instance : 𝗘𝗤 L ⪯ cutBase T :=
  WeakerThan.ofSubset (by exact Set.subset_union_right)

theorem cutBase_sentential {p : M} (hp : p ∈ (cutBase T).Δ₁Class) : L.IsSentence p := by
  change p ∈ (cutLift T ∪ 𝗘𝗤 L).Δ₁Class at hp
  rcases Theory.Δ₁Class.mem_union.mp hp with h | h
  · exact (cutLift_mem_iff T).mp h |>.2
  · exact (Theory.Δ₁.Sentential.forall_isSentence (𝗘𝗤 L)) p h

theorem cutBase_includes_old (hT : ∀ p ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence p)
    {p : M} (hp : p ∈ T.Δ₁Class) : p ∈ (cutBase T).Δ₁Class := by
  change p ∈ (cutLift T ∪ 𝗘𝗤 L).Δ₁Class
  exact Theory.Δ₁Class.mem_union.mpr <| Or.inl ((cutLift_exact_of_sentential T hT).mpr hp)

end TruthLib.RigidityArithmeticUpper.CutLanguage
