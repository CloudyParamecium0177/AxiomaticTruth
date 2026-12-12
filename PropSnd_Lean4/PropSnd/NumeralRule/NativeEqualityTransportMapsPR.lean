import PropSnd.NumeralRule.NativeEqualityTransportFoldPR
import PropSnd.NumeralRule.NativeEqualityTransportCoordinates
import PropSnd.NumeralRule.NativeVectorSubstitution

/-! Canonical coordinates for transporting a one-variable native formula.
The arithmetic atomic certificate program remains separate. -/
namespace PropSnd.NumeralRule.NativeEqualityTransportMapsPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeVectorSubstitution NativeEqualityTransportCoordinates
open NativeEqualityTransportFoldPR
open scoped LO.FirstOrder.Arithmetic
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem depth_and {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) (d : V) :
    depthFormula (p ^⋏ q) d = depthFormula p d ^⋏ depthFormula q d := by
  induction d using paInd
  · unfold depthFormula; arith_def
  case z => simp [depthFormula_zero]
  case step d ih =>
    have h₁ := (depthFormula_legal hp.isSemiformula d).isUFormula
    have h₂ := (depthFormula_legal hq.isSemiformula d).isUFormula
    rw [depthFormula_step (by rw [ih]; simp [h₁,h₂]),ih,depthFormula_step h₁,
      depthFormula_step h₂,shift_and h₁ h₂]

theorem depth_or {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) (d : V) :
    depthFormula (p ^⋎ q) d = depthFormula p d ^⋎ depthFormula q d := by
  induction d using paInd
  · unfold depthFormula; arith_def
  case z => simp [depthFormula_zero]
  case step d ih =>
    have h₁ := (depthFormula_legal hp.isSemiformula d).isUFormula
    have h₂ := (depthFormula_legal hq.isSemiformula d).isUFormula
    rw [depthFormula_step (by rw [ih]; simp [h₁,h₂]),ih,depthFormula_step h₁,
      depthFormula_step h₂,shift_or h₁ h₂]

theorem depth_all {p : V} (hp : IsUFormula ℒₒᵣ p) (d : V) :
    depthFormula (^∀ p) d = ^∀ (depthFormula p d) := by
  induction d using paInd
  · unfold depthFormula; arith_def
  case z => simp [depthFormula_zero]
  case step d ih =>
    have h₁ := (depthFormula_legal hp.isSemiformula d).isUFormula
    rw [depthFormula_step (by rw [ih]; simp [h₁]),ih,depthFormula_step h₁,shift_all h₁]

theorem depth_ex {p : V} (hp : IsUFormula ℒₒᵣ p) (d : V) :
    depthFormula (^∃ p) d = ^∃ (depthFormula p d) := by
  induction d using paInd
  · unfold depthFormula; arith_def
  case z => simp [depthFormula_zero]
  case step d ih =>
    have h₁ := (depthFormula_legal hp.isSemiformula d).isUFormula
    rw [depthFormula_step (by rw [ih]; simp [h₁]),ih,depthFormula_step h₁,shift_ex h₁]


def mapAtP (t : Program) : Program :=
  let d := Program.fst (.snd .arg)
  let X := Program.snd (.snd .arg)
  .call vectorSubstP
    (.pair (.call depthVecP (.pair d (.call t X)))
      (.call depthFormulaP (.pair d (.fst .arg))))

def shiftGuardP (h : Program) : Program := .call depthFormulaP (.pair (.fst .arg) (.call h (.snd .arg)))

theorem mapAtP_primrec (t : Program) : Primrec (Native.run (mapAtP t)) := Native.run_primrec _

theorem mapAtP_exact (t : Program) {a d X : V} (ht : IsTerm ℒₒᵣ (t.eval X))
    (ha : IsSemiformula ℒₒᵣ (d+1) a) :
    atNode (mapAtP t) a d X =
      subst ℒₒᵣ (depthVec (t.eval X) d) (depthFormula a d) := by
  have H := vectorSubstOut_exact (depthVec_legal ht d) (depthFormula_legal ha d).isUFormula
  simpa [atNode,mapAtP,vectorSubstOut,depthVec,depthFormula] using H

theorem mapAnd (t : Program) {X : V} (ht : IsTerm ℒₒᵣ (t.eval X)) {p q d : V}
    (hp : IsSemiformula ℒₒᵣ (d+1) p) (hq : IsSemiformula ℒₒᵣ (d+1) q) :
    atNode (mapAtP t) (p ^⋏ q) d X =
      atNode (mapAtP t) p d X ^⋏ atNode (mapAtP t) q d X := by
  rw [mapAtP_exact t ht (by simp [hp,hq]),mapAtP_exact t ht hp,mapAtP_exact t ht hq,
    depth_and hp.isUFormula hq.isUFormula,substs_and
    (depthFormula_legal hp d).isUFormula (depthFormula_legal hq d).isUFormula]

theorem mapOr (t : Program) {X : V} (ht : IsTerm ℒₒᵣ (t.eval X)) {p q d : V}
    (hp : IsSemiformula ℒₒᵣ (d+1) p) (hq : IsSemiformula ℒₒᵣ (d+1) q) :
    atNode (mapAtP t) (p ^⋎ q) d X =
      atNode (mapAtP t) p d X ^⋎ atNode (mapAtP t) q d X := by
  rw [mapAtP_exact t ht (by simp [hp,hq]),mapAtP_exact t ht hp,mapAtP_exact t ht hq,
    depth_or hp.isUFormula hq.isUFormula,substs_or
    (depthFormula_legal hp d).isUFormula (depthFormula_legal hq d).isUFormula]

theorem mapLegal (t : Program) {X : V} (ht : IsTerm ℒₒᵣ (t.eval X)) {p d : V}
    (hp : IsSemiformula ℒₒᵣ (d+1) p) : IsFormula ℒₒᵣ (atNode (mapAtP t) p d X) := by
  rw [mapAtP_exact t ht hp]
  exact (depthFormula_legal hp d).subst (depthVec_legal ht d)

private def childMatrix (t p d : V) : V :=
  subst ℒₒᵣ (qVec ℒₒᵣ (depthVec t d)) (depthFormula p d)

theorem mapAll (t : Program) {X : V} (ht : IsTerm ℒₒᵣ (t.eval X)) {p d : V}
    (hp : IsSemiformula ℒₒᵣ ((d+1)+1) p) :
    ∃ m, IsSemiformula ℒₒᵣ 1 m ∧ atNode (mapAtP t) (^∀ p) d X = ^∀ m ∧
      atNode (mapAtP t) p (d+1) X = free ℒₒᵣ m := by
  let m := childMatrix (t.eval X) p d
  have hp' := depthFormula_legal hp d
  refine ⟨m,?_,?_,?_⟩
  · simpa [m,childMatrix] using hp'.subst (depthVec_legal ht d).qVec
  · rw [mapAtP_exact t ht (by simp [hp]),depth_all hp.isUFormula,substs_all hp'.isUFormula]
    rfl
  · rw [mapAtP_exact t ht hp,←coordinate_open ht hp]
    rfl

theorem mapEx (t : Program) {X : V} (ht : IsTerm ℒₒᵣ (t.eval X)) {p d : V}
    (hp : IsSemiformula ℒₒᵣ ((d+1)+1) p) :
    ∃ m, IsSemiformula ℒₒᵣ 1 m ∧ atNode (mapAtP t) (^∃ p) d X = ^∃ m ∧
      atNode (mapAtP t) p (d+1) X = free ℒₒᵣ m := by
  let m := childMatrix (t.eval X) p d
  have hp' := depthFormula_legal hp d
  refine ⟨m,?_,?_,?_⟩
  · simpa [m,childMatrix] using hp'.subst (depthVec_legal ht d).qVec
  · rw [mapAtP_exact t ht (by simp [hp]),depth_ex hp.isUFormula,substs_ex hp'.isUFormula]
    rfl
  · rw [mapAtP_exact t ht hp,←coordinate_open ht hp]
    rfl

private theorem guard_exact (h : Program) (d X : V) :
    (shiftGuardP h).eval ⟪d,X⟫ = depthFormula (h.eval X) d := by
  simp [shiftGuardP,depthFormula]

/-- Actual internally supplied terms and guard satisfy every coordinate
law of the fold. Only the separate emitted atomic certificates are
assumed; this records the exact remaining obligation. -/
theorem dynamicCoordinates (l r h F : Program) (B X : V)
    (hl : IsTerm ℒₒᵣ (l.eval X)) (hr : IsTerm ℒₒᵣ (r.eval X))
    (hh : IsFormula ℒₒᵣ (h.eval X))
    (hleaf : ∀ a d : V, a+d ≤ B → IsSemiformula ℒₒᵣ (d+1) a → π₁ (a-1) < 4 →
      (𝗣𝗔 : ArithmeticTheory).DerivationOf (atNode F a d X)
        (transportContext ((shiftGuardP h).eval ⟪d,X⟫)
          (atNode (mapAtP l) a d X) (atNode (mapAtP r) a d X))) :
    Coordinates (mapAtP l) (mapAtP r) (shiftGuardP h) F B X := by
  constructor
  · intro a d ha; exact mapLegal l hl ha
  · intro a d ha; exact mapLegal r hr ha
  · intro d; rw [guard_exact]; exact depthFormula_legal hh d
  · intro d; rw [guard_exact,guard_exact,depthFormula_step (depthFormula_legal hh d).isUFormula]
  · intro a b d ha hb; exact mapAnd l hl ha hb
  · intro a b d ha hb; exact mapAnd r hr ha hb
  · intro a b d ha hb; exact mapOr l hl ha hb
  · intro a b d ha hb; exact mapOr r hr ha hb
  · intro a d ha
    obtain ⟨a₁,ha₁,e₁,e₁'⟩ := mapAll l hl ha
    obtain ⟨a₂,ha₂,e₂,e₂'⟩ := mapAll r hr ha
    exact ⟨a₁,a₂,ha₁,ha₂,e₁,e₂,e₁',e₂'⟩
  · intro a d ha
    obtain ⟨a₁,ha₁,e₁,e₁'⟩ := mapEx l hl ha
    obtain ⟨a₂,ha₂,e₂,e₂'⟩ := mapEx r hr ha
    exact ⟨a₁,a₂,ha₁,ha₂,e₁,e₂,e₁',e₂'⟩
  · exact hleaf

end
end PropSnd.NumeralRule.NativeEqualityTransportMapsPR
