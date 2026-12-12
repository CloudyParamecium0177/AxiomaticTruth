import TruthLib.RigidityFullReflectionStages
import Foundation.FirstOrder.Arithmetic.R0.Representation

/-! Raw code compiler for the variable slot of the native unrestricted
reflection constructor. We preserve the pinned formula literally,
including its binder order. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def graphTemplate : ArithmeticSemisentence 4 :=
  “pc y k q.
    ∃ z₀, !qqBvarDef z₀ 0 ∧ ∃ m, !numeralGraph m q ∧ ∃ bs, !bvarVecDef bs 1 k ∧
    ∃ v₁, !adjoinDef v₁ m bs ∧ ∃ v₀, !adjoinDef v₀ z₀ v₁ ∧ ∃ c, !ssnumsCodeGraph c k ∧
    ∃ a, !(substsGraph ℒₒᵣ) a v₀ c ∧ ∃ u, !adjoinDef u z₀ 0 ∧
    ∃ pr, !(substsGraph ℒₒᵣ) pr u pc ∧
    ∃ sh, !(substsGraph ℒₒᵣ) sh bs q ∧ ∃ i₂, !(impGraph ℒₒᵣ) i₂ pr sh ∧
    ∃ i₁, !(impGraph ℒₒᵣ) i₁ a i₂ ∧ ∃ al, !qqAllDef al i₁ ∧ !qqAllsDef y al k”

noncomputable def graphFixed (pc : ℕ) : ArithmeticSemisentence 3 :=
  “y k q.
    ∃ z₀, !qqBvarDef z₀ 0 ∧ ∃ m, !numeralGraph m q ∧ ∃ bs, !bvarVecDef bs 1 k ∧
    ∃ v₁, !adjoinDef v₁ m bs ∧ ∃ v₀, !adjoinDef v₀ z₀ v₁ ∧ ∃ c, !ssnumsCodeGraph c k ∧
    ∃ a, !(substsGraph ℒₒᵣ) a v₀ c ∧ ∃ u, !adjoinDef u z₀ 0 ∧
    ∃ pr, !(substsGraph ℒₒᵣ) pr u ↑pc ∧
    ∃ sh, !(substsGraph ℒₒᵣ) sh bs q ∧ ∃ i₂, !(impGraph ℒₒᵣ) i₂ pr sh ∧
    ∃ i₁, !(impGraph ℒₒᵣ) i₁ a i₂ ∧ ∃ al, !qqAllDef al i₁ ∧ !qqAllsDef y al k”

theorem q_subst {k n : ℕ} (v : Fin k → Semiterm ℒₒᵣ Empty n) :
    (Rew.subst v).q = Rew.subst (#0 :> (Rew.bShift ∘ v)) := by
  ext x
  · cases x using Fin.cases <;> simp [Function.comp_def]
  · exact Empty.elim x

theorem rew_numeral {k n : ℕ} (w : Rew ℒₒᵣ Empty k Empty n) (c : ℕ) :
    w (↑c : Semiterm ℒₒᵣ Empty k) = (↑c : Semiterm ℒₒᵣ Empty n) := by
  change w ((Semiterm.Operator.numeral ℒₒᵣ c).operator ![]) =
    (Semiterm.Operator.numeral ℒₒᵣ c).operator ![]
  rw [w.operator]
  congr 1
  funext i
  exact Fin.elim0 i

theorem cons_of_pos {α : Type} {n : ℕ} (a : α) (v : Fin n → α)
    (i : Fin (n+1)) (hi : i.val ≠ 0) :
    (a :> v) i = v ⟨i.val-1, by omega⟩ := by
  cases i using Fin.cases
  · exact (hi rfl).elim
  · simp

theorem cons_of_zero {α : Type} {n : ℕ} (a : α) (v : Fin n → α)
    (i : Fin (n+1)) (hi : i.val = 0) : (a :> v) i = a := by
  have e : i = 0 := Fin.ext hi
  simp [e]

set_option maxHeartbeats 1000000 in
theorem graph_specialize (c : ℕ)
    (v : Fin 4 → Semiterm ℒₒᵣ Empty 3)
    (hv : v = ((↑c : Semiterm ℒₒᵣ Empty 3) :> fun j : Fin 3 => #j)) :
    (graphTemplate ⇜ v) = graphFixed c := by
  subst v
  simp only [graphTemplate, graphFixed, Rewriting.subst, Rewriting.app_exs,
    LogicalConnective.HomClass.map_and, ← TransitiveRewriting.comp_app]
  simp only [q_subst, Rew.subst_comp_subst, Matrix.comp₂,
    Matrix.comp₃, Rew.subst_bvar, rew_numeral]
  simp (disch := decide) only [Function.comp_apply, cons_of_zero, cons_of_pos,
    Rew.bShift_bvar, rew_numeral]
  rfl



noncomputable def reflectionGraphRaw (c : ℕ) : ℕ :=
  substNumeralParams 3 (⌜graphTemplate⌝ : ℕ) c

theorem substNumeralParam_computable (k c : ℕ) : Computable (substNumeralParams k c) := by
  apply computable_iff_sigma1.mpr
  let _ : 𝚺ᴬ₁-Function₂ (substNumeralParams k : ℕ → ℕ → ℕ) :=
    (ssnumParams.defined (V := ℕ) (k := k)).to_definable
  exact Bounding.HierarchySymbol.DefinableFunction₂.comp
    (Bounding.HierarchySymbol.DefinableFunction.const c)
    (Bounding.HierarchySymbol.DefinableFunction.var 0)

theorem reflectionGraphRaw_computable : Computable reflectionGraphRaw :=
  substNumeralParam_computable 3 ⌜graphTemplate⌝

set_option maxHeartbeats 1600000 in
theorem reflectionGraphRaw_quoteFixed (c : ℕ) :
    reflectionGraphRaw c = (⌜graphFixed c⌝ : ℕ) := by
  let v : Fin 4 → Semiterm ℒₒᵣ Empty 3 := (↑c : Semiterm ℒₒᵣ Empty 3) :> fun j : Fin 3 => #j
  have hv : (fun i : Fin 4 => (⌜v i⌝ : ℕ)) = (numeral c :> fun j : Fin 3 => ^#↑↑j) := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [v]
  change substNumeralParams 3 (⌜graphTemplate⌝ : ℕ) c = _
  calc
    _ = (⌜graphTemplate ⇜ v⌝ : ℕ) := by
      rw [Semisentence.quote_substs, substNumeralParams]
      apply congrArg (fun a : Fin 4 → ℕ => subst ℒₒᵣ (matrixToVec a) (⌜graphTemplate⌝ : ℕ))
      symm
      simpa using hv
    _ = _ := by rw [graph_specialize c v rfl]

theorem reflectionGraphRaw_quote (T : ArithmeticTheory) [T.Δ₁] :
    reflectionGraphRaw (Encodable.encode T.standardProvability.prov) =
      (⌜(uniformReflectionCodeGraph T).val⌝ : ℕ) := by
  have hs : graphFixed (Encodable.encode T.standardProvability.prov) =
      (uniformReflectionCodeGraph T).val := rfl
  exact (reflectionGraphRaw_quoteFixed _).trans (congrArg (fun p : ArithmeticSemisentence 3 =>
    (⌜p⌝ : ℕ)) hs)

end TruthLib.RigidityFullReflection
