import PropSnd.Reflection.GlobalNamedChart
import PropSnd.Reflection.FoundationNamedFormulaTransport

namespace PropSnd.Reflection

open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def inductionRowP : Program := .replace (.fst (.fst .arg))
  (.num (.snd .arg)) (.snd (.fst .arg))

private theorem inductionRow_eval (v f a : V) :
    inductionRowP.eval ⟪⟪v,f⟫,a⟫ = replace v (num a) f := by
  simp [inductionRowP]

/-- Θ on the actual old truth predicate induces full model-internal
induction along the numeric instances of any internal named code. -/
theorem namedInstance_induction {T : V → Prop} (ind : ThetaInduction T) (v f : V)
    (base : T (replace v (num 0) f))
    (step : ∀ a, T (replace v (num a) f) → T (replace v (num (a+1)) f)) :
    ∀ a, T (replace v (num a) f) := by
  intro a
  rw [← inductionRow_eval]
  apply namedProgramTrace ind
  · rwa [inductionRow_eval]
  · intro i _ h
    rw [inductionRow_eval] at h ⊢
    exact step _ h

/-- Θ already suffices to make the induction axiom for any (possibly
nonstandard) translated one-variable named matrix true. -/
theorem truth_indCode_theta {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {v f : V} (legal : Sent (indCode v f)) : T (indCode v f) := by
  obtain ⟨hleft, hright⟩ := (sent_imp_iff _ _).mp legal
  obtain ⟨hz, hstep⟩ := (sent_and_iff _ _).mp hleft
  apply (cl.impl hleft hright).mpr
  intro h
  obtain ⟨base, step⟩ := (cl.and _ _ hz hstep).mp h
  apply (cl.allQ _ _ hright).mpr
  apply namedInstance_induction ind v f
  · simpa [num, Code.shift] using base
  · intro a ha
    have th := (cl.allQ _ _ hstep).mp step a
    have leg := sentInstance hstep a
    rw [sub_imp, compose_formula] at th leg
    obtain ⟨l,r⟩ := (sent_imp_iff _ _).mp leg
    exact (by simpa [num] using (cl.impl l r).mp th ha)

/-- The actual truth of the Foundation decoder obeys induction in its top
numeral slot. The tail may have nonstandard length; each of its entries is
an actual closed term. The decoder is evaluated only once to obtain the
base matrix for the old truth trace. -/
theorem foundationEnvNumeral_induction {T : V → Prop} (ind : ThetaInduction T)
    {p w n : V} (hp : IsSemiformula ℒₒᵣ (n+1) p) (hw : len w = n)
    (hc : ∀ i < n, ClosedTerm w.[i])
    (base : T (foundationEnvFormula (num 0 ∷ w) p))
    (step : ∀ a, T (foundationEnvFormula (num a ∷ w) p) →
      T (foundationEnvFormula (num (a+1) ∷ w) p)) :
    ∀ a, T (foundationEnvFormula (num a ∷ w) p) := by
  have inst (a : V) : foundationEnvFormula (num a ∷ w) p =
      replace (foundationEnvTemp w) (num a) (foundationEnvFormula (foundationEnvPush w) p) :=
    foundationEnvFormula_push_replace hp hw (num_closed a) (fun i hi => hc i hi _ _)
  simp only [inst] at base step ⊢
  exact namedInstance_induction ind _ _ base step

end PropSnd.Reflection
