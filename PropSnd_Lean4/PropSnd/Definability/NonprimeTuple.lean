import PropSnd.Definability.NonprimeHull

namespace PropSnd.Definability.Nonprime
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

private noncomputable def pack : {n : ℕ} → (Fin n → M) → M
  | 0, _ => 0
  | _+1, v => ⟪v 0, pack (v ·.succ)⟫

private noncomputable def unpack : (n : ℕ) → M → Fin n → M
  | 0, _ => ![]
  | n+1, z => π₁ z :> unpack n (π₂ z)

private theorem unpack_pack {n : ℕ} (v : Fin n → M) : unpack n (pack v) = v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih => simp [unpack, pack, ih]

private noncomputable def top : ℕ → M → M
  | 0, _ => 0
  | n+1, b => ⟪b, top n b⟫

private theorem pack_le_top {n : ℕ} (v : Fin n → M) (b : M) (hv : ∀ i, v i ≤ b) :
    pack v ≤ top n b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact pair_le_pair (hv 0) (ih _ (fun i => hv i.succ))

private theorem unpack_definable {n : ℕ} (i : Fin n) :
    Language.DefinableFunction₁ ℒₒᵣ (fun z : M => unpack n z i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => change Language.DefinableFunction₁ ℒₒᵣ (fun z : M => π₁ z); definability
    | succ i =>
      let g (z : M) := unpack n z i
      haveI : Language.DefinableFunction₁ ℒₒᵣ g := ih i
      change Language.DefinableFunction₁ ℒₒᵣ (fun z : M => g (π₂ z))
      exact Language.DefinableFunction₁.comp (F := g) (by definability)

/-- The PA finite-box maximum for every standard arity and every positive
internal bound, without any external finiteness hypothesis on the box. -/
theorem arithmetic_box_max {n : ℕ} (f : (Fin n → M) → M)
    [Language.DefinableFunction ℒₒᵣ f] (b : M) (hb : 0 < b) :
    ∃ w : Fin n → M, (∀ i, w i < b) ∧ ∀ v : Fin n → M, (∀ i, v i < b) → f v ≤ f w := by
  let g (z : M) := f (unpack n z)
  let P (z : M) := ∀ i, unpack n z i < b
  haveI : Language.DefinableFunction₁ ℒₒᵣ g := by
    exact Language.DefinableFunction.substitution
      (F := f) (f := fun i v => unpack n (v 0) i) inferInstance unpack_definable
  haveI : Language.DefinablePred ℒₒᵣ P := by
    change Language.Definable ℒₒᵣ (fun v : Fin 1 → M => ∀ i, unpack n (v 0) i < b)
    apply Language.Definable.fintype_all
    intro i
    let h (z : M) := unpack n z i
    haveI : Language.DefinableFunction₁ ℒₒᵣ h := unpack_definable i
    change Language.Definable ℒₒᵣ (fun v : Fin 1 → M => h (v 0) < b)
    exact Language.DefinableRel.comp (P := (· < ·)) (hP := by definability) (unpack_definable i) (Language.DefinableFunction.const b)
  let z : Fin n → M := fun _ => 0
  have bound (v : Fin n → M) (hv : ∀ i, v i < b) :
      pack v < top n b + 1 := lt_succ_iff_le.mpr (pack_le_top v b (fun i => (hv i).le))
  obtain ⟨i, _, hi, hm⟩ := arithmetic_bounded_set_max g P (top n b + 1) (pack z)
    (bound z (fun _ => hb)) (by simpa [P, z, unpack_pack] using (fun _ : Fin n => hb))
  refine ⟨unpack n i, hi, fun v hv => ?_⟩
  simpa [g, unpack_pack] using hm (pack v) (bound v hv) (by simpa [P, unpack_pack] using hv)
end PropSnd.Definability.Nonprime
