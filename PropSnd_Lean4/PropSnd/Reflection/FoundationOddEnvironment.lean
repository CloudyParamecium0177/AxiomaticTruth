import PropSnd.Reflection.FoundationFormulaFreeOdd
import PropSnd.Witness.Satisfaction

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def oddStep : Program := .plus (.times Program.k (Program.constant 2)) .one

private noncomputable def oddNames (n : V) : V := Program.tab oddStep n 0

@[simp] private theorem oddNames_len (n : V) : len (oddNames n) = n := by simp [oddNames]

private theorem oddNames_nth {n i : V} (hi : i < n) :
    (oddNames n).[i] = i*2+1 := by
  rw [oddNames, Program.tab_entry _ _ _ _ hi]
  simp [oddStep,Program.k]

private theorem odd_injective {i j : V} (h : i*2+1 = j*2+1) : i = j := by
  have mul : i*2 = j*2 := add_right_cancel h
  exact mul_right_cancel₀ (by simp : (2 : V) ≠ 0) mul

private theorem odd_distinct (n : V) : DistinctUpTo (len (oddNames n)) (oddNames n) := by
  intro i hi j hj h
  simp only [oddNames_len] at hi hj
  rw [oddNames_nth hi, oddNames_nth hj] at h
  exact odd_injective h

/-- Put a Foundation free-value vector into the actual named environment
with the decoder's odd keys. This arithmetical map preserves defaults on
values outside the finite length. -/
noncomputable def foundationOddEnv (f : V) : V := zipEnv (oddNames (len f)) f

theorem foundationOddEnv_lookup (f i : V) :
    lookupE (foundationOddEnv f) (i*2+1) = f.[i] := by
  by_cases h : i < len f
  · have hi : i < len (oddNames (len f)) := by simpa
    simpa only [foundationOddEnv, oddNames_nth h] using
      lookup_zip (α := f) (odd_distinct (len f)) hi
  · rw [nth_lt_len (le_of_not_gt h)]
    apply lookup_zip_fresh (odd_distinct (len f))
    intro j hj
    have hj' : j < len f := by simpa using hj
    rw [oddNames_nth hj']
    intro eq
    exact h (odd_injective eq ▸ hj')

private def projectStep : Program :=
  .call lookupP (.pair Program.par oddStep)

/-- Extract all odd-coordinate values needed below the chosen support bound. -/
noncomputable def foundationOddProject (g e : V) : V := Program.tab projectStep g e

theorem foundationOddProject_nth {g e i : V} (hi : i < g) :
    (foundationOddProject g e).[i] = lookupE e (i*2+1) := by
  rw [foundationOddProject, Program.tab_entry _ _ _ _ hi]
  simp [projectStep, Program.par, oddStep, Program.k, lookupP, lookupE, lookupUpTo]

theorem dx_foundationOddProject {D : V → V → Prop} {g e p : V}
    (hp : IsUFormula ℒₒᵣ p) (hscope : (p+1)*4 ≤ g) :
    Dx D (foundationEnvFormula 0 p) (foundationOddEnv (foundationOddProject g e)) ↔
      Dx D (foundationEnvFormula 0 p) e := by
  apply Dx_congr
  intro x hx
  have hxg : x < g := by
    by_contra hn
    exact ((PropSnd.Witness.freeIn_iff_zero _ _).mp hx)
      (foundationEnvFormula_scope hp hscope x 0 (le_of_not_gt hn))
  obtain ⟨i,rfl⟩ := foundationEnvFormula_nil_free_odd hp hx
  have hi : i < g :=
    (lt_of_le_of_lt (le_add_right (le_mul_of_one_le_right (zero_le _) (by simp))) hxg)
  rw [foundationOddEnv_lookup, foundationOddProject_nth hi]

end PropSnd.Reflection
