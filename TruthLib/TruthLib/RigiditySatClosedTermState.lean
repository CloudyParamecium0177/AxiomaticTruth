import TruthLib.RigidityArithmeticUpperNormalizerCorrect
import TruthLib.RigiditySatClosedTermStateOps

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem closeMatrixTerms_wf {k e p : M} (hc : ClosedTerms e)
    (hp : IsSemiformula ℒₒᵣ (k+len e) p) :
    IsSemiformula ℒₒᵣ k (closeMatrixTerms k e p) :=
  hp.subst (retainClosedVec_wf k e hc)

private theorem compile_closeTerms_bounded_state {k e p : M}
    (hc : ClosedTerms e) (hp : IsSemiformula ℒₒᵣ (k+len e) p) (hb : IsBounded p) :
    closeTermsState k e (compile (k+len e) p) = compile k (closeMatrixTerms k e p) := by
  rw [compile_bounded hp hb,compile_bounded (closeMatrixTerms_wf hc hp)
    ((closeMatrixTerms_bounded_iff hc hp).mpr hb)]
  simp [closeTermsState,closeTermsCandidate,leaf]

theorem compile_closeMatrixTerms_state {k e p : M}
    (hc : ClosedTerms e) (hp : IsSemiformula ℒₒᵣ (k+len e) p) :
    closeTermsState k e (compile (k+len e) p) = compile k (closeMatrixTerms k e p) := by
  suffices h : ∀ n p : M, IsSemiformula ℒₒᵣ n p → ∀ k e : M, k+len e = n → ClosedTerms e →
      closeTermsState k e (compile n p) = compile k (closeMatrixTerms k e p) from h _ _ hp k e rfl hc
  intro n p hp
  apply IsSemiformula.pi1_structural_induction (L:=ℒₒᵣ)
    (P := fun n p => ∀ k e : M, k+len e = n → ClosedTerms e →
      closeTermsState k e (compile n p) = compile k (closeMatrixTerms k e p))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · unfold closeTermsState closeTermsCandidate closeMatrixTerms retainClosedVec
    definability
  · intro n j r v hr hv k e h hc
    subst n
    exact compile_closeTerms_bounded_state hc (IsSemiformula.rel.mpr ⟨hr,hv⟩) (by simp)
  · intro n j r v hr hv k e h hc
    subst n
    exact compile_closeTerms_bounded_state hc (IsSemiformula.nrel.mpr ⟨hr,hv⟩) (by simp)
  · intro n k e h hc
    subst n
    exact compile_closeTerms_bounded_state hc (by simp) (by simp)
  · intro n k e h hc
    subst n
    exact compile_closeTerms_bounded_state hc (by simp) (by simp)
  · intro n p q hp hq ihp ihq k e h hc
    subst n
    have hh : IsSemiformula ℒₒᵣ (k+len e) (p ^⋏ q) := by simp [hp,hq]
    by_cases hb : IsBounded (p ^⋏ q)
    · exact compile_closeTerms_bounded_state hc hh hb
    · have hb' := mt (closeMatrixTerms_bounded_iff hc hh).mp hb
      have he : closeMatrixTerms k e (p ^⋏ q) =
          closeMatrixTerms k e p ^⋏ closeMatrixTerms k e q :=
        substs_and hp.isUFormula hq.isUFormula
      rw [compile_and hp.isUFormula hq.isUFormula,he,
        compile_and (closeMatrixTerms_wf hc hp).isUFormula (closeMatrixTerms_wf hc hq).isUFormula]
      rw [he] at hb'
      simp only [favorBounded,hb,hb',ite_false]
      rw [closeTermsState_joins hc (compile_stateView hp) (compile_stateView hq),ihp k e rfl hc,ihq k e rfl hc]
  · intro n p q hp hq ihp ihq k e h hc
    subst n
    have hh : IsSemiformula ℒₒᵣ (k+len e) (p ^⋎ q) := by simp [hp,hq]
    by_cases hb : IsBounded (p ^⋎ q)
    · exact compile_closeTerms_bounded_state hc hh hb
    · have hb' := mt (closeMatrixTerms_bounded_iff hc hh).mp hb
      have he : closeMatrixTerms k e (p ^⋎ q) =
          closeMatrixTerms k e p ^⋎ closeMatrixTerms k e q :=
        substs_or hp.isUFormula hq.isUFormula
      rw [compile_or hp.isUFormula hq.isUFormula,he,
        compile_or (closeMatrixTerms_wf hc hp).isUFormula (closeMatrixTerms_wf hc hq).isUFormula]
      rw [he] at hb'
      simp only [favorBounded,hb,hb',ite_false]
      rw [closeTermsState_joins hc (compile_stateView hp) (compile_stateView hq),ihp k e rfl hc,ihq k e rfl hc]
  · intro n p hp ih k e h hc
    subst n
    have hh : IsSemiformula ℒₒᵣ (k+len e) (^∀ p) := by simpa using hp
    have hp' : IsSemiformula ℒₒᵣ ((k+1)+len e) p := by simpa only [add_right_comm k 1] using hp
    by_cases hb : IsBounded (^∀ p)
    · exact compile_closeTerms_bounded_state hc hh hb
    · have hb' := mt (closeMatrixTerms_bounded_iff hc hh).mp hb
      have he := closeMatrixTerms_all (k:=k) (e:=e) hc hp.isUFormula
      rw [compile_all hp.isUFormula,he,compile_all (closeMatrixTerms_wf hc hp').isUFormula]
      rw [he] at hb'
      simp only [favorBounded,hb,hb',ite_false]
      rw [closeTermsState_bindPi hc (compile_stateView hp),ih (k+1) e (add_right_comm k 1 (len e)) hc]
  · intro n p hp ih k e h hc
    subst n
    have hh : IsSemiformula ℒₒᵣ (k+len e) (^∃ p) := by simpa using hp
    have hp' : IsSemiformula ℒₒᵣ ((k+1)+len e) p := by simpa only [add_right_comm k 1] using hp
    by_cases hb : IsBounded (^∃ p)
    · exact compile_closeTerms_bounded_state hc hh hb
    · have hb' := mt (closeMatrixTerms_bounded_iff hc hh).mp hb
      have he := closeMatrixTerms_exs (k:=k) (e:=e) hc hp.isUFormula
      rw [compile_exs hp.isUFormula,he,compile_exs (closeMatrixTerms_wf hc hp').isUFormula]
      rw [he] at hb'
      simp only [favorBounded,hb,hb',ite_false]
      rw [closeTermsState_bindSig hc (compile_stateView hp),ih (k+1) e (add_right_comm k 1 (len e)) hc]

#print axioms compile_closeMatrixTerms_state
end TruthLib.RigidityArithmeticUpper.SatBlock
