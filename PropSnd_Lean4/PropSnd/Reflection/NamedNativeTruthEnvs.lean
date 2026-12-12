import PropSnd.Reflection.NamedNativeTruthAtoms

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.NumeralRule.NamedEncode
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Definability.CanonicalTermValue
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1000000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- A finite coded valuation admits a valuation on the decoder's odd-name
namespace, including all duplicates and all out-of-domain defaults.
This is an arithmetic existence result, independent of truth. -/
theorem exists_native_odd_env (e : V) :
    ∃ f : V, ∀ x, lookupE f (x*2+1) = lookupE e x := by
  have main : ∀ k : V, ∃ f : V, ∀ x, lookupE f (x*2+1) = lookupUpTo k e x := by
    apply paInd
    · arith_def
    · exact ⟨0,fun x => by simp⟩
    · intro k hk
      obtain ⟨f,hf⟩ := hk
      let v := π₁ (nth e k)
      let a := π₂ (nth e k)
      refine ⟨concat f ⟪v*2+1,a⟫,?_⟩
      intro x
      rw [lookupE_concat,lookupUpTo_succ]
      have hv : (v*2+1 = x*2+1) = (v = x) := propext
        ⟨fun eq => mul_right_cancel₀ (by simp : (2:V) ≠ 0) (add_right_cancel eq),
          fun eq => by rw [eq]⟩
      change (if v*2+1 = x*2+1 then a else _) = (if v=x then a else _)
      simp only [hv,hf]
  exact main (len e)


/-- Matched updates stay matched at every internal name. -/
theorem native_odd_env_update {e f : V}
    (h : ∀ z, lookupE f (z*2+1) = lookupE e z) (y a z : V) :
    lookupE (concat f ⟪y*2+1,a⟫) (z*2+1) =
      lookupE (concat e ⟪y,a⟫) z := by
  rw [lookupE_concat,lookupE_concat]
  have hi : (y*2+1 = z*2+1) = (y=z) := propext
    ⟨fun eq => mul_right_cancel₀ (by simp : (2:V) ≠ 0) (add_right_cancel eq),
      fun eq => by rw [eq]⟩
  simp only [hi,h]

end PropSnd.Reflection
