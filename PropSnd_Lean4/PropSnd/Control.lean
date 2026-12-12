import PropSnd.Transport

namespace PropSnd.Control

/-- Replacing the period by 1 makes the wrong row i=2 pass at a=0.
    The valuation is the parity of each atom index. -/
theorem bad_gap_counterexample :
    Shift.Guard (fun j => j % 2 = 1) 3 1 0 2 ∧
    (3 % 2 = 1) ∧ ¬ ((3 + 1) % 2 = 1) := by
  refine ⟨?_, by decide, by decide⟩
  intro s _
  change (s + 0) % 2 = 1 ↔ (s + 2) % 2 = 1
  omega

end PropSnd.Control
