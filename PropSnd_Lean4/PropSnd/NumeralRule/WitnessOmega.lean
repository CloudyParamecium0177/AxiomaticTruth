import PropSnd.NumeralRule.WitnessPrefix
import PropSnd.NumeralRule.FreeGenerator

/-! Exact one-variable openness of the generated consistency row.  This
allows the finite-extension list code to be supplied by a fixed arithmetic
graph instead of assuming it was available as a numeral when the syntax
was generated. -/
namespace PropSnd.NumeralRule.CountableWitness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Reflection PropSnd.Witness
open Code

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def omegaOpenP (base : Semisentence ℒₒᵣ 2) : Program :=
  .neg (.replace .zero (.num (.snd .arg)) (.call (FreeGenerator.pProgram base) (.fst .arg)))

noncomputable def omegaOpen (base : Semisentence ℒₒᵣ 2) (i w : V) : V :=
  (omegaOpenP base).eval ⟪i,w⟫

theorem omegaOpen_eq (base : Semisentence ℒₒᵣ 2) (i w : V) :
    omegaOpen base i w = Code.neg (replace 0 (num w) (FreeGenerator.p base i)) := by
  simp [omegaOpen, omegaOpenP, FreeGenerator.p, Program.neg, Program.tag, Code.neg]

private theorem two_ne_zero : (2:V) ≠ 0 := by exact_mod_cast (by decide : (2:ℕ) ≠ 0)

theorem omegaOpen_instance (base : Semisentence ℒₒᵣ 2) (i w k : V) :
    replace 2 (num k) (omegaOpen base i w) = Code.neg (Internal.atCode base i k w) := by
  rw [omegaOpen_eq, Code.sub_neg,
    Subst.replace_comm two_ne_zero (num_closed k) (num_closed w),
    FreeGenerator.instantiate_K, Internal.atCode]

theorem omegaOpen_only (base : Semisentence ℒₒᵣ 2) (i w : V) : Only 2 (omegaOpen base i w) := by
  intro z r hz
  rw [omegaOpen_eq, Code.sub_neg]
  have H := FreeGenerator.p_onlyKW base i
  by_cases he : z = 0
  · subst z
    rw [Subst.replace_replace_same (num_closed w) r]
  · congr 1
    by_contra hn
    have hfree : FreeIn z (replace 0 (num w) (FreeGenerator.p base i)) := ⟨r,hn⟩
    obtain ⟨u,hu⟩ := (freeIn_replace_iff (Ne.symm he) (num_closed w) _).mp hfree
    exact hu (H z u he hz)

end PropSnd.NumeralRule.CountableWitness
