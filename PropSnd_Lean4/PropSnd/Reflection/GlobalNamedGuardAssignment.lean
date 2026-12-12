import PropSnd.Reflection.GlobalNamedGuard
import PropSnd.Witness.Satisfaction

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Evaluation of the actual order guard with named assignments.  The
reserve may not be either of the two argument names. -/
theorem dx_guardLess_vars {D : V → V → Prop} (cs : CSClauses D)
    {w x y : V} (hx : w ≠ x) (hy : w ≠ y) (e : V) :
    Dx D (guardLess w (variableTerm x) (variableTerm y)) e ↔ lookupE e x < lookupE e y := by
  rw [guardLess, Dx_exQ cs]
  simp only [Dx_eqn cs, tvalE_add, tvalE_succ, tvalE_var, lookupE_concat, hx, hy, if_false, if_true]
  constructor
  · rintro ⟨j, e⟩
    rw [← e]
    simp
  · intro h
    obtain ⟨j,e⟩ := le_iff_exists_add.mp (succ_le_iff_lt.mpr h)
    exact ⟨j, by simpa [add_assoc, add_comm j] using e.symm⟩

theorem dx_namedBallOpen {D : V → V → Prop} (cs : CSClauses D)
    {w x g : V} (hwx : w ≠ x) (hwg : w ≠ g) (hxg : x ≠ g)
    (p e : V) :
    Dx D (namedBallOpen x g w p) e ↔
      ∀ a < lookupE e g, Dx D p (concat e ⟪x,a⟫) := by
  rw [namedBallOpen, Dx_allQ cs]
  apply forall_congr'
  intro a
  rw [Dx_imp cs, dx_guardLess_vars cs hwx hwg]
  simp [lookupE_concat, hxg]

end PropSnd.Reflection
