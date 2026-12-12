import TruthLib.RigidityNativeConcreteCutoff

/-! A specified alternative PA presentation with an explicitly ordered
arithmetic base list. This does not change the membership theorem; its
raw axiom-characteristic digits need not equal the opaque old order. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Theory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

@[instance_reducible] noncomputable def explicitPAMinus : (𝗣𝗔⁻ : ArithmeticTheory).Δ₁ :=
  (Δ₁.ofList nativePAMinusList).ofEq (by
    ext φ
    exact nativePAMinusList_exact φ)

@[instance_reducible] noncomputable def explicitPA : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  explicitPAMinus.add InductionScheme.delta1_univ

noncomputable def explicitPAStartCodes : ℕ × ℕ :=
  @axiomCodes 𝗣𝗔 explicitPA

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem explicitPAMinus_class (p : V) :
    p ∈ (@Theory.Δ₁Class V _ ℒₒᵣ _ _ 𝗣𝗔⁻ explicitPAMinus) ↔ p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class := by
  change (V ⊧/![p] (Δ₁.ofList nativePAMinusList).ch.val) ↔ _
  rw [satisfies_ofList_ch,mem_peanoMinus_Δ₁Class_iff]
  simp only [nativePAMinusList_exact]

theorem explicitPA_class (p : V) :
    p ∈ (@Theory.Δ₁Class V _ ℒₒᵣ _ _ 𝗣𝗔 explicitPA) ↔ p ∈ 𝗣𝗔.Δ₁Class := by
  rw [Peano.mem_Δ₁Class_iff]
  let : (𝗣𝗔⁻ : ArithmeticTheory).Δ₁ := explicitPAMinus
  have h :
      p ∈ (𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ fun _ ↦ True).Δ₁Class ↔
        p ∈ (𝗣𝗔⁻ : ArithmeticTheory).Δ₁Class ∨ InductionR (fun _ => True) p :=
    Δ₁Class.mem_union.trans (.or .rfl
      ((InductionR.defined (hcond := ⟨by simp,fun _ => by simp⟩)).df ![p]))
  exact h.trans (.or (explicitPAMinus_class p) .rfl)

theorem explicitPA_sameProof (d p : V) :
    @Bootstrapping.Proof V _ _ ℒₒᵣ _ _ 𝗣𝗔 explicitPA d p ↔ Proof 𝗣𝗔 d p := by
  constructor
  · rintro ⟨h,hd⟩
    exact ⟨h,@Derivation.of_ss V _ _ ℒₒᵣ _ _ 𝗣𝗔 explicitPA 𝗣𝗔 inferInstance
      (fun q hq => (explicitPA_class q).mp hq) d hd⟩
  · rintro ⟨h,hd⟩
    exact ⟨h,@Derivation.of_ss V _ _ ℒₒᵣ _ _ 𝗣𝗔 inferInstance 𝗣𝗔 explicitPA
      (fun q hq => (explicitPA_class q).mpr hq) d hd⟩

#print axioms explicitPA_class
#print axioms explicitPA_sameProof
end
end TruthLib.RigidityFullReflection
