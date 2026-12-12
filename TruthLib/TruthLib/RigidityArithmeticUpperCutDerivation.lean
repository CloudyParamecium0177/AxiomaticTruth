import TruthLib.RigidityArithmeticUpperCutSubstitution

/-! Old-arithmetic derivation codes can be read unchanged by the checker
in the enlarged language. Only actual axiom inclusion is required. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem old_formula_set {s : M} (hs : IsFormulaSet ℒₒᵣ s) : IsFormulaSet L s :=
  fun _ h => (old_formula (hs _ h)).1

theorem old_setShift {s : M} (hs : IsFormulaSet ℒₒᵣ s) : setShift L s = setShift ℒₒᵣ s := by
  apply mem_ext
  intro p
  simp only [mem_setShift_iff]
  constructor <;> rintro ⟨q,hq,rfl⟩
  · exact ⟨q,hq,(old_formula (hs q hq)).2⟩
  · exact ⟨q,hq,(old_formula (hs q hq)).2.symm⟩

theorem old_substs1 {p t : M} (hp : IsSemiformula ℒₒᵣ 1 p)
    (ht : IsTerm ℒₒᵣ t) : substs1 L t p = substs1 ℒₒᵣ t p :=
  old_formula_subst hp (show IsSemitermVec ℒₒᵣ 1 0 ?[t] from by simp [ht])

theorem old_free {p : M} (hp : IsSemiformula ℒₒᵣ 1 p) : free L p = free ℒₒᵣ p := by
  simp only [free,(old_formula hp).2]
  exact old_substs1 hp.shift (by simp)

variable (T : ArithmeticTheory) [T.Δ₁] (U : Theory L) [U.Δ₁]
variable (ax : ∀ p : M, p ∈ T.Δ₁Class → p ∈ U.Δ₁Class)

include ax in
theorem old_derivation {d : M} (hd : Derivation T d) : Derivation U d := by
  apply Derivation.induction1 (T := T) 𝚺 (P := Derivation U) (by definability) hd
  · intro s hs p hp hn
    exact Derivation.axL (old_formula_set hs) hp (by simpa only [old_formula_neg (hs p hp)] using hn)
  · intro s hs hp
    exact Derivation.verumIntro (old_formula_set hs) hp
  · intro s hs p q dp dq hp hdp hdq idp idq
    exact Derivation.andIntro hp ⟨hdp.1,idp⟩ ⟨hdq.1,idq⟩
  · intro s hs p q d hp hd ih
    exact Derivation.orIntro hp ⟨hd.1,ih⟩
  · intro s hs p d hp hd ih
    have hf : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hp
    exact Derivation.allIntro hp
      ⟨by simpa only [old_free hf,old_setShift hs] using hd.1,ih⟩
  · intro s hs p t d hp ht hd ih
    have hf : IsSemiformula ℒₒᵣ 1 p := by simpa using hs _ hp
    exact Derivation.exsIntro hp (old_term ht).1
      ⟨by simpa only [old_substs1 hf ht] using hd.1,ih⟩
  · intro s hs d h hd ih
    exact Derivation.wkRule (old_formula_set hs) h ⟨rfl,ih⟩
  · intro s hs d h hd ih
    rw [h,← old_setShift hd.isFormulaSet]
    exact Derivation.shiftRule ⟨rfl,ih⟩
  · intro s hs p d₁ d₂ hd₁ hd₂ ih₁ ih₂
    have hp : IsFormula ℒₒᵣ p := hd₁.isFormulaSet p (by simp)
    exact Derivation.cutRule ⟨hd₁.1,ih₁⟩
      ⟨by simpa only [old_formula_neg hp] using hd₂.1,ih₂⟩
  · intro s hs p hp h
    exact Derivation.axm (old_formula_set hs) hp (ax p h)

include ax in
theorem old_provable {p : M} (hp : Provable T p) : Provable U p := by
  obtain ⟨d,h⟩ := hp
  exact ⟨d,h.1,old_derivation T U ax h.2⟩

end TruthLib.RigidityArithmeticUpper.CutLanguage
