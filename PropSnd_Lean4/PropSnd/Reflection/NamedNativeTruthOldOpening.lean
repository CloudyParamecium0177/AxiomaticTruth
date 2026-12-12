import PropSnd.Reflection.NamedSemanticSubst

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private subFormulaTest from PropSnd.Arithmetic.Legality

theorem old_noBinder_above (z : V) : ∀ p < z, NoBinder z p := by
  apply paStrong
  · arith_def
  intro p ih ht
  rcases formulaCases p with ⟨l,r,rfl⟩ | ⟨q,rfl⟩ | ⟨q,s,rfl⟩ | ⟨x,q,rfl⟩
  · simp
  · have hq : q < Code.neg q := by simpa [Code.neg] using tag_lt q 1 (by decide)
    exact (noBinder_neg _ _).mpr (ih _ hq (hq.trans ht))
  · have h := tag_lt (⟪q,s⟫ : V) 2 (by decide)
    have hq : q < Code.and q s := (le_pair_left _ _).trans_lt h
    have hs : s < Code.and q s := (le_pair_right _ _).trans_lt h
    exact (noBinder_and ..).mpr ⟨ih _ hq (hq.trans ht),ih _ hs (hs.trans ht)⟩
  · have h := tag_lt (⟪x,q⟫ : V) 3 (by decide)
    have hx : x < Code.allQ x q := (le_pair_left _ _).trans_lt h
    have hq : q < Code.allQ x q := (le_pair_right _ _).trans_lt h
    exact (noBinder_all ..).mpr ⟨(hx.trans ht).ne,ih _ hq (hq.trans ht)⟩

theorem old_safeFresh_open {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p y x e : V} (hp : p < y) (a : V) :
    Dx (Dof T) (Code.replace x (Code.variableTerm y) p) (concat e ⟪y,a⟫) ↔
      Dx (Dof T) p (concat e ⟪x,a⟫) := by
  have safe : SubstSafe (Code.variableTerm y) p := by
    intro z hz
    have he : z = y := by
      by_contra hn
      apply hz
      simp [Ne.symm hn]
    simpa [he] using old_noBinder_above y p hp
  rw [dx_captureSafe_subst cl ind safe]
  simp only [tvalE_var,lookupE_concat,if_true]
  apply Dx_congr (Dof T)
  intro z hz
  have hn : y ≠ z := by
    intro h
    subst z
    exact ((freeIn_iff_zero _ _).mp hz) (subFormulaTest p y 0 (Or.inr hp))
  rw [lookupE_concat,lookupE_concat]
  simp [lookupE_concat,hn]

end PropSnd.Reflection
