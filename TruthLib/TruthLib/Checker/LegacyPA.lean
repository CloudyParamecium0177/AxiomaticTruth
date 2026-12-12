module

public import TruthLib.Checker.LegacyInduction
public import AlphaCentauri.Bootstrapping.Proof.Deduction
public import Foundation.FirstOrder.Incompleteness.Consistency

/-!
# Two PA presentations on the current internal syntax

The finite part of the old checker was not the current PA⁻: its gap
witness was unbounded. Use the old search predicate on induction axioms.
For the transfer argument the only non-shared axiom is derived rather than
identified. The conclusion quantifies over arbitrary internal sequents.
-/

@[expose] public section
namespace TruthLib.Checker.Legacy
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

abbrev unboundedGap : ArithmeticSentence := “∀ x y, x < y → ∃ z, x + z = y”

/-- The 17 arithmetic leaves of the old PA⁻ together with equality. -/
inductive IsLegacyAxiom : ArithmeticSentence → Prop
  | equal         : ∀ φ ∈ 𝗘𝗤 ℒₒᵣ, IsLegacyAxiom φ
  | addZero       : IsLegacyAxiom PeanoMinus.Axiom.addZero
  | addAssoc      : IsLegacyAxiom PeanoMinus.Axiom.addAssoc
  | addComm       : IsLegacyAxiom PeanoMinus.Axiom.addComm
  | addEqOfLt     : IsLegacyAxiom unboundedGap
  | zeroLe        : IsLegacyAxiom PeanoMinus.Axiom.zeroLe
  | zeroLtOne     : IsLegacyAxiom PeanoMinus.Axiom.zeroLtOne
  | oneLeOfZeroLt : IsLegacyAxiom PeanoMinus.Axiom.oneLeOfZeroLt
  | addLtAdd      : IsLegacyAxiom PeanoMinus.Axiom.addLtAdd
  | mulZero       : IsLegacyAxiom PeanoMinus.Axiom.mulZero
  | mulOne        : IsLegacyAxiom PeanoMinus.Axiom.mulOne
  | mulAssoc      : IsLegacyAxiom PeanoMinus.Axiom.mulAssoc
  | mulComm       : IsLegacyAxiom PeanoMinus.Axiom.mulComm
  | mulLtMul      : IsLegacyAxiom PeanoMinus.Axiom.mulLtMul
  | distr         : IsLegacyAxiom PeanoMinus.Axiom.distr
  | ltIrrefl      : IsLegacyAxiom PeanoMinus.Axiom.ltIrrefl
  | ltTrans       : IsLegacyAxiom PeanoMinus.Axiom.ltTrans
  | ltTri         : IsLegacyAxiom PeanoMinus.Axiom.ltTri

def minus : ArithmeticTheory := Set.ofPred IsLegacyAxiom

def pa : ArithmeticTheory := minus ∪ InductionScheme ℒₒᵣ (fun _ ↦ True)

instance minusEq : 𝗘𝗤 ℒₒᵣ ⪯ minus :=
  Entailment.WeakerThan.ofSubset fun φ h ↦ IsLegacyAxiom.equal φ h

private theorem old_split {σ : ArithmeticSentence} (h : σ ∈ minus) :
    σ ∈ 𝗣𝗔⁻ ∨ σ = unboundedGap := by
  cases h with
  | equal _ h => exact .inl (IsPeanoMinusAxiom.equal _ h)
  | addZero => exact .inl (IsPeanoMinusAxiom.addZero)
  | addAssoc => exact .inl (IsPeanoMinusAxiom.addAssoc)
  | addComm => exact .inl (IsPeanoMinusAxiom.addComm)
  | addEqOfLt => exact .inr rfl
  | zeroLe => exact .inl (IsPeanoMinusAxiom.zeroLe)
  | zeroLtOne => exact .inl (IsPeanoMinusAxiom.zeroLtOne)
  | oneLeOfZeroLt => exact .inl (IsPeanoMinusAxiom.oneLeOfZeroLt)
  | addLtAdd => exact .inl (IsPeanoMinusAxiom.addLtAdd)
  | mulZero => exact .inl (IsPeanoMinusAxiom.mulZero)
  | mulOne => exact .inl (IsPeanoMinusAxiom.mulOne)
  | mulAssoc => exact .inl (IsPeanoMinusAxiom.mulAssoc)
  | mulComm => exact .inl (IsPeanoMinusAxiom.mulComm)
  | mulLtMul => exact .inl (IsPeanoMinusAxiom.mulLtMul)
  | distr => exact .inl (IsPeanoMinusAxiom.distr)
  | ltIrrefl => exact .inl (IsPeanoMinusAxiom.ltIrrefl)
  | ltTrans => exact .inl (IsPeanoMinusAxiom.ltTrans)
  | ltTri => exact .inl (IsPeanoMinusAxiom.ltTri)

private theorem new_split {σ : ArithmeticSentence} (h : σ ∈ 𝗣𝗔⁻) :
    σ ∈ minus ∨ σ = PeanoMinus.Axiom.addEqOfLt := by
  cases h with
  | equal _ h => exact .inl (IsLegacyAxiom.equal _ h)
  | addZero => exact .inl (IsLegacyAxiom.addZero)
  | addAssoc => exact .inl (IsLegacyAxiom.addAssoc)
  | addComm => exact .inl (IsLegacyAxiom.addComm)
  | addEqOfLt => exact .inr rfl
  | zeroLe => exact .inl (IsLegacyAxiom.zeroLe)
  | zeroLtOne => exact .inl (IsLegacyAxiom.zeroLtOne)
  | oneLeOfZeroLt => exact .inl (IsLegacyAxiom.oneLeOfZeroLt)
  | addLtAdd => exact .inl (IsLegacyAxiom.addLtAdd)
  | mulZero => exact .inl (IsLegacyAxiom.mulZero)
  | mulOne => exact .inl (IsLegacyAxiom.mulOne)
  | mulAssoc => exact .inl (IsLegacyAxiom.mulAssoc)
  | mulComm => exact .inl (IsLegacyAxiom.mulComm)
  | mulLtMul => exact .inl (IsLegacyAxiom.mulLtMul)
  | distr => exact .inl (IsLegacyAxiom.distr)
  | ltIrrefl => exact .inl (IsLegacyAxiom.ltIrrefl)
  | ltTrans => exact .inl (IsLegacyAxiom.ltTrans)
  | ltTri => exact .inl (IsLegacyAxiom.ltTri)

theorem finite : Set.Finite minus :=
  (PeanoMinus.finite.insert unboundedGap).subset fun _ h ↦ (old_split h).symm

noncomputable instance minusDeltaOne : minus.Δ₁ := Theory.Δ₁.ofFinite _ finite
noncomputable instance paDeltaOne : pa.Δ₁ := minusDeltaOne.add inductionSchemeDeltaOne

/-- For the unbounded witness z we have z ≤ x + z by the common
axioms. This proof uses none of the induction scheme. -/
theorem minus_proves_bounded : minus ⊢ PeanoMinus.Axiom.addEqOfLt := by
  apply Arithmetic.complete.{0}
  intro M _ _
  have az : ∀ x : M, x + 0 = x := by
    simpa [models_iff] using Theory.models M minus IsLegacyAxiom.addZero
  have ac : ∀ x y : M, x + y = y + x := by
    simpa [models_iff] using Theory.models M minus IsLegacyAxiom.addComm
  have m : ∀ x y z : M, x < y → x + z < y + z := by
    simpa [models_iff] using Theory.models M minus IsLegacyAxiom.addLtAdd
  have tr : ∀ x y z : M, x < y → y < z → x < z := by
    simpa [models_iff] using Theory.models M minus IsLegacyAxiom.ltTrans
  have zp : (0 : M) < 1 := by
    simpa [models_iff] using Theory.models M minus IsLegacyAxiom.zeroLtOne
  have zle : ∀ x : M, (0 : M) ≤ x := by
    have h := Theory.models M minus IsLegacyAxiom.zeroLe
    simp only [models_iff] at h
    exact h
  have gap : ∀ x y : M, x < y → ∃ z, x + z = y := by
    simpa [models_iff] using Theory.models M minus IsLegacyAxiom.addEqOfLt
  simp only [models_iff]
  suffices ∀ x y : M, x < y → ∃ z < y + 1, x + z = y by
    simpa [Semiformula.eval_bexsLTSucc] using this
  intro x y h
  obtain ⟨z, hz⟩ := gap x y h
  refine ⟨z, ?_, hz⟩
  have step : y < y + 1 := by
    simpa only [ac 0 y, ac 1 y, az] using m 0 1 y zp
  rcases le_def.mp (zle x) with hx | hx
  · have e : z = y := by rw [← hz, ← hx, ac, az]
    exact e.symm ▸ step
  · refine tr _ y _ ?_ step
    simpa only [ac 0 z, az, hz] using m 0 x z hx

theorem modern_proves_unbounded : 𝗣𝗔⁻ ⊢ unboundedGap := by
  apply Arithmetic.complete.{0}
  intro M _ _
  simpa [models_iff] using (Arithmetic.add_eq_of_lt (M := M))

private theorem modern_proves_minus {σ : ArithmeticSentence} (h : σ ∈ minus) : 𝗣𝗔 ⊢ σ := by
  obtain h' | rfl := old_split h
  · exact Entailment.by_axm (Or.inl h')
  · exact Entailment.WeakerThan.pbl modern_proves_unbounded

private theorem pa_proves_modern_minus {σ : ArithmeticSentence} (h : σ ∈ 𝗣𝗔⁻) : pa ⊢ σ := by
  obtain h' | rfl := new_split h
  · exact Entailment.by_axm (Or.inl h')
  · have : minus ⪯ pa := Entailment.WeakerThan.ofSubset fun _ h' ↦ Or.inl h'
    exact Entailment.WeakerThan.pbl minus_proves_bounded

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem enumerated {T : ArithmeticTheory} (h : Set.Finite T) (p : V) :
    p ∈ @Theory.Δ₁Class V _ ℒₒᵣ _ _ T (Theory.Δ₁.ofFinite T h) ↔
    ∃ σ ∈ T, p = (⌜σ⌝ : V) := by
  simpa using! Derivation.mem_deltaClass_ofList_iff (V := V) h.toFinset.toList p

theorem mem_pa (p : V) :
    p ∈ pa.Δ₁Class ↔ (∃ σ ∈ minus, p = (⌜σ⌝ : V)) ∨ Recognizes p := by
  have h := @Theory.Δ₁Class.mem_union ℒₒᵣ _ _ minus
    (InductionScheme ℒₒᵣ (fun _ ↦ True)) V _ minusDeltaOne inductionSchemeDeltaOne p
  exact h.trans <| Iff.or (enumerated finite p) ((recognizes_defined (M := V)).df ![p])

/-- On the common internal codes the legacy axiom check is included
in the native one away from a *single* label. The induction branch uses
the full internal recognizer, not a standard list of instances. -/
theorem old_off_gap (p : V) (ne : p ≠ (⌜unboundedGap⌝ : V)) (h : p ∈ pa.Δ₁Class) :
    p ∈ 𝗣𝗔.Δ₁Class := by
  rcases (mem_pa p).mp h with ⟨σ,hσ,rfl⟩ | hI
  · rcases old_split hσ with hs | rfl
    · exact Δ₁Class.mem_iff.mpr (.inl hs)
    · exact (ne rfl).elim
  · exact Peano.mem_Δ₁Class_iff.mpr (.inr ((recognizes_iff p).mp hI))

/-- Reverse inclusion away from the bounded gap axiom. -/
theorem new_off_gap (p : V) (ne : p ≠ (⌜PeanoMinus.Axiom.addEqOfLt⌝ : V))
    (h : p ∈ 𝗣𝗔.Δ₁Class) : p ∈ pa.Δ₁Class := by
  rcases Peano.mem_Δ₁Class_iff.mp h with hf | hI
  · obtain ⟨σ,hσ,rfl⟩ := (enumerated PeanoMinus.finite p).mp hf
    rcases new_split hσ with hs | rfl
    · exact Δ₁Class.mem_iff.mpr (.inl hs)
    · exact (ne rfl).elim
  · exact (mem_pa p).mpr (.inr ((recognizes_iff p).mpr hI))

private theorem by_leaf {T : ArithmeticTheory} [T.Δ₁] {p : V}
    (h : p ∈ T.Δ₁Class) (hp : IsFormula ℒₒᵣ p) : Provable T p :=
  Derivable.toProvable (Derivable.by_axm (by simp [hp]) p (by simp) h)

theorem old_leaf (p : V) (h : p ∈ pa.Δ₁Class) (hp : IsFormula ℒₒᵣ p) :
    Provable 𝗣𝗔 p := by
  rcases (mem_pa p).mp h with ⟨σ,hσ,rfl⟩ | hI
  · exact internalize_provability (modern_proves_minus hσ)
  · exact by_leaf (Peano.mem_Δ₁Class_iff.mpr (.inr ((recognizes_iff p).mp hI))) hp

theorem new_leaf (p : V) (h : p ∈ 𝗣𝗔.Δ₁Class) (hp : IsFormula ℒₒᵣ p) :
    Provable pa p := by
  rcases Peano.mem_Δ₁Class_iff.mp h with hf | hI
  · obtain ⟨σ,hσ,rfl⟩ := (enumerated PeanoMinus.finite p).mp hf
    exact internalize_provability (pa_proves_modern_minus hσ)
  · exact by_leaf ((mem_pa p).mpr (.inr ((recognizes_iff p).mpr hI))) hp

/-- The *same* internal end-sequent on each side. No preservation of
individual derivation numbers is asserted between these presentations. -/
theorem derivable_iff (s : V) : Derivable pa s ↔ Derivable 𝗣𝗔 s :=
  ⟨Derivable.of_forall_provable old_leaf, Derivable.of_forall_provable new_leaf⟩

theorem provable_iff (p : V) : Provable pa p ↔ Provable 𝗣𝗔 p := by
  rw [internal_provable_iff_internal_derivable, internal_provable_iff_internal_derivable,
    derivable_iff]

/-- Internal proof existence, not only a scheme over standard formulas. -/
theorem isigma1_proves_provable_iff :
    𝗜𝚺₁ ⊢ ∀¹* ((provable pa).val 🡘 (provable 𝗣𝗔).val) := by
  apply provable_iff_of_models_iff.{0}
  intro W _ _ e
  exact (Provable.defined (V := W) (T := pa)).df e |>.trans
    ((provable_iff (e 0)).trans ((Provable.defined (V := W) (T := 𝗣𝗔)).df e).symm)

theorem isigma1_proves_consistency_iff :
    𝗜𝚺₁ ⊢ pa.consistent.val 🡘 𝗣𝗔.consistent.val := by
  apply Arithmetic.complete.{0}
  intro W _ _
  simp only [models_iff, LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq,
    consistent.defined, Theory.Consistent, provable_iff]

end TruthLib.Checker.Legacy
