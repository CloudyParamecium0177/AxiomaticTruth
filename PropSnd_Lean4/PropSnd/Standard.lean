import PropSnd.ShiftProof
import PropSnd.Realization

/-!
A concrete application of the proof generator to the truth calculation. Here
the rows are indexed by Lean's naturals. This theorem uses neither truth-table
evaluation nor induction on a row's truth. Its hypothesis `sound` is about
ordinary finite ND trees, so the theorem concerns ordinary finite syntax.
See Realization for the distinct, arbitrary-domain formulation.
-/

namespace PropSnd.Standard

universe u

theorem exact_of_closed_selector
    {α : Type u} (T : Form α → Prop)
    (andLaw : ∀ p q, T (.conj p q) ↔ (T p ∧ T q))
    (impLaw : ∀ p q, T (.imp p q) ↔ (T p → T q))
    (sound : ∀ p, ND [] p → T p)
    (Z payload bound : Nat → Form α) (b : Nat) (out : Form α)
    (endpointTruth : T (ShiftProof.endpoints Z b))
    (boundTruth : ∀ a, T (bound a) ↔ a < b)
    (existsLaw : T out ↔ ∃ a, T (.conj (bound a)
        (matrix (ShiftProof.rows Z payload b a)))) :
    T out ↔ ∃ a, a < b ∧ T (payload a) := by
  let C : Realization.PropositionalTruth (Form α) :=
    { holds := T, conj := Form.conj, impl := Form.imp, bicond := Form.iff,
      holds_conj := andLaw, holds_impl := impLaw,
      holds_bicond := fun p q => by
        change T (.conj (.imp p q) (.imp q p)) ↔ (T p ↔ T q)
        rw [andLaw, impLaw, impLaw]
        exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩ }
  apply Realization.exact_of_instance_proofs C (fun f => Nonempty (ND [] f))
    (fun f h => h.elim (sound f)) (fun a => a < b) bound
    (fun a => matrix (ShiftProof.rows Z payload b a)) payload
    (ShiftProof.endpoints Z b) out endpointTruth boundTruth existsLaw
  intro a ha
  exact ⟨ShiftProof.closedProof Z payload ha⟩

/-- A literal arithmetic instance of (4) for every position in a list of
    closed arithmetic sentences, with the result returned as proof data. -/
def listInstanceProof (fs : List Syntax.Sentence) (j : Fin fs.length) :
    ND [] (ShiftProof.skeleton
      (ShiftProof.instanceFormula (fun k => (Syntax.payloadAt fs k).val) 0 fs.length j.val)) :=
  ShiftProof.numeralInstanceProof (fun k => (Syntax.payloadAt fs k).val) 0
    j.isLt (fun k => (Syntax.payloadAt fs k).property)

end PropSnd.Standard
