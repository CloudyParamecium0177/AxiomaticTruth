import PropSnd.Reflection.FoundationNamedFormulaEnv
import PropSnd.Reflection.FoundationNamedTermSubst
import PropSnd.Reflection.FoundationEnvTermValue
import PropSnd.Reflection.GlobalNamedGuardAssignment

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open PropSnd.Definability.CanonicalTermValue (value)
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Updating a name which does not occur in a term leaves its value unchanged. -/
theorem tvalE_update_irrelevant {t name : V} (h : Code.replaceTerm name 0 t = t) (e a : V) :
    tvalE (concat e ⟪name,a⟫) t = tvalE e t := by
  apply tvalE_congr
  intro x hx
  have hne : x ≠ name := fun he => by subst x; exact hx h
  rw [lookupE_concat, if_neg hne.symm]

/-- Exact order at arbitrary internally coded named terms, provided the
guard's private witness name is absent from both arguments. -/
theorem dx_guardLess_terms {D : V → V → Prop} (cs : CSClauses D)
    {x t u : V} (ht : Code.replaceTerm x 0 t = t) (hu : Code.replaceTerm x 0 u = u) (e : V) :
    Dx D (guardLess x t u) e ↔ tvalE e t < tvalE e u := by
  rw [guardLess, Dx_exQ cs]
  simp only [Dx_eqn cs, tvalE_add, tvalE_succ, tvalE_var, lookupE_concat,
    tvalE_update_irrelevant ht, tvalE_update_irrelevant hu]
  constructor
  · rintro ⟨j, h⟩
    rw [← h]
    simp
  · intro h
    obtain ⟨j,hj⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr h)
    exact ⟨j, by simpa [add_assoc, add_comm j] using hj.symm⟩

theorem foundationEnvTerm_avoids_guard {n t w : V}
    (ht : IsSemiterm ℒₒᵣ n t)
    (hw : ∀ i < n, Code.replaceTerm 0 0 w.[i] = w.[i]) :
    Code.replaceTerm 0 0 (foundationEnvTerm w t) = foundationEnvTerm w t :=
  (foundationEnvTerm_replace_of_entries ht (fun i hi => (hw i hi).symm)
    (fun i => by simp)).symm

/-- Every legal positive arithmetic atom of the actual Foundation decoder
has the right old satisfaction value in every compatible coded assignment. -/
theorem foundationEnvFormula_atom_truth {D : V → V → Prop} (cs : CSClauses D)
    {n k R w a b free e : V}
    (hR : (ℒₒᵣ).IsRel k R) (hw : IsSemitermVec ℒₒᵣ k n w)
    (hvals : ∀ i < n, tvalE e a.[i] = b.[i])
    (hfree : ∀ i, lookupE e (i*2+1) = free.[i])
    (hguard : ∀ i < n, Code.replaceTerm 0 0 a.[i] = a.[i]) :
    Dx D (foundationEnvFormula a (^rel k R w)) e ↔
      if R = 0 then value b free w.[0] = value b free w.[1]
      else value b free w.[0] < value b free w.[1] := by
  have hsize : k = 2 :=
    (LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic.isRel_iff_LOR.mp hR).elim And.left And.left
  have h0 : (0 : V) < k := by simp [hsize]
  have h1 : (1 : V) < k := by simp [hsize]
  have t0 := foundationEnvTerm_value (hw.nth h0) hvals hfree
  have t1 := foundationEnvTerm_value (hw.nth h1) hvals hfree
  rw [foundationEnvFormula_rel a hR hw.isUTerm]
  by_cases h : R = 0
  · simp only [h, if_true, Dx_eqn cs, t0, t1]
  · simp only [h, if_false]
    rw [dx_guardLess_terms cs (foundationEnvTerm_avoids_guard (hw.nth h0) hguard)
      (foundationEnvTerm_avoids_guard (hw.nth h1) hguard), t0, t1]

/-- The negative primitive of Foundation NNF is decoded as named
negation of the same exact arithmetic atom. -/
theorem foundationEnvFormula_natom_truth {D : V → V → Prop} (cs : CSClauses D)
    {n k R w a b free e : V}
    (hR : (ℒₒᵣ).IsRel k R) (hw : IsSemitermVec ℒₒᵣ k n w)
    (hvals : ∀ i < n, tvalE e a.[i] = b.[i])
    (hfree : ∀ i, lookupE e (i*2+1) = free.[i])
    (hguard : ∀ i < n, Code.replaceTerm 0 0 a.[i] = a.[i]) :
    Dx D (foundationEnvFormula a (^nrel k R w)) e ↔
      ¬ (if R = 0 then value b free w.[0] = value b free w.[1]
        else value b free w.[0] < value b free w.[1]) := by
  rw [foundationEnvFormula_nrel a hR hw.isUTerm, Dx_neg cs,
    ← foundationEnvFormula_rel a hR hw.isUTerm,
    foundationEnvFormula_atom_truth cs hR hw hvals hfree hguard]

end PropSnd.Reflection
