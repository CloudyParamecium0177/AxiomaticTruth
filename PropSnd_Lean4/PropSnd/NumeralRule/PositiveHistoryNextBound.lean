
import PropSnd.NumeralRule.PositiveHistoryQueryBound
import PropSnd.NumeralRule.WitnessTable
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessTable
open scoped LO.FirstOrder.Arithmetic
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def witnessMaxP : Program :=
  .recN .zero (maxP Program.acc (.entry Program.par Program.k))

noncomputable def witnessMax (n w : V) : V := witnessMaxP.eval ⟪n,w⟫

@[simp] theorem witnessMax_zero (w : V) : witnessMax 0 w = 0 := by simp [witnessMax,witnessMaxP]

theorem witnessMax_succ (n w : V) :
    witnessMax (n+1) w = max (witnessMax n w) (nth w n) := by
  unfold witnessMax witnessMaxP
  rw [Program.eval_rec_succ,maxP_eval]
  simp [Program.acc,Program.par,Program.k]

theorem witnessMax_bound (w : V) : ∀ n i : V, i<n → nth w i ≤ witnessMax n w := by
  apply paInd
  · unfold witnessMax
    arith_def
  · simp
  · intro n ih i hi
    rw [witnessMax_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
    · exact (ih i h).trans (le_max_left _ _)
    · exact le_max_right _ _

def signMaxP : Program :=
  .recN .zero (maxP Program.acc (.call (signBit (.fst .arg) (.snd .arg)) (.pair Program.par Program.k)))

noncomputable def signMax (n z : V) : V := signMaxP.eval ⟪n,z⟫

theorem signMax_succ (n z : V) :
    signMax (n+1) z = max (signMax n z) ((signBit (.fst .arg) (.snd .arg)).eval ⟪z,n⟫) := by
  unfold signMax signMaxP
  rw [Program.eval_rec_succ,maxP_eval]
  simp [Program.acc,Program.par,Program.k]

theorem signMax_bound (z : V) : ∀ n i : V, i<n →
    (signBit (.fst .arg) (.snd .arg)).eval ⟪z,i⟫ ≤ signMax n z := by
  apply paInd
  · unfold signMax
    arith_def
  · simp
  · intro n ih i hi
    rw [signMax_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
    · exact (ih i h).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Arguments are b, table v, resulting list K', canonical source
table z, common-witness bound g, and the chosen arithmetic majorant a. -/
def nextBoundP : Program :=
  let b := Program.fst .arg
  let v := Program.fst (.snd .arg)
  let K := Program.fst (.snd (.snd .arg))
  let z := Program.fst (.snd (.snd (.snd .arg)))
  let g := Program.fst (.snd (.snd (.snd (.snd .arg))))
  let a := Program.snd (.snd (.snd (.snd (.snd .arg))))
  let ws := Program.snd v
  let vs := .call witnessMaxP (.pair (.length ws) ws)
  let bs := .call signMaxP (.pair (.plus b .one) (.fst v))
  .plus .one (maxP b (maxP v (maxP K (maxP z (maxP g (maxP a (maxP vs bs)))))))

noncomputable def nextBound (b v K z g a : V) : V :=
  nextBoundP.eval ⟪b,⟪v,⟪K,⟪z,⟪g,a⟫⟫⟫⟫⟫

theorem nextBound_eq (b v K z g a : V) :
    nextBound b v K z g a =
      1 + max b (max v (max K (max z (max g (max a
        (max (witnessMax (len (π₂ v)) (π₂ v)) (signMax (b+1) (π₁ v)))))))) := by
  simp [nextBound,nextBoundP,signMax,witnessMax]

theorem nextBound_inequalities (b v K z g a : V) :
    b < nextBound b v K z g a ∧ v < nextBound b v K z g a ∧
      K < nextBound b v K z g a ∧ z < nextBound b v K z g a ∧
      g < nextBound b v K z g a ∧ a < nextBound b v K z g a ∧
      (∀ i < len (π₂ v), nth (π₂ v) i < nextBound b v K z g a) ∧
      (∀ i ≤ b, (signBit (.fst .arg) (.snd .arg)).eval ⟪π₁ v,i⟫ < nextBound b v K z g a) := by
  let m := max b (max v (max K (max z (max g (max a
    (max (witnessMax (len (π₂ v)) (π₂ v)) (signMax (b+1) (π₁ v))))))))
  have hn : nextBound b v K z g a = m+1 := by rw [nextBound_eq,add_comm]
  rw [hn]
  simp only [lt_succ_iff_le,m]
  refine ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))),
    ?_,?_⟩
  · intro i hi
    exact (witnessMax_bound (π₂ v) (len (π₂ v)) i hi).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))
  · intro i hi
    exact (signMax_bound (π₁ v) (b+1) i (lt_succ_iff_le.mpr hi)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))

def nextBoundGraph : Semisentence ℒₒᵣ 7 :=
  “b v k z g a y. ∃ d₁ d₂ d₃ d₄ d₅, !pairDef d₁ g a ∧ !pairDef d₂ z d₁ ∧
    !pairDef d₃ k d₂ ∧ !pairDef d₄ v d₃ ∧ !pairDef d₅ b d₄ ∧ !nextBoundP.graph y d₅”

theorem nextBoundGraph_read (b v K z g a y : V) :
    Semiformula.Evalbm V ![b,v,K,z,g,a,y] nextBoundGraph ↔ y = nextBound b v K z g a := by
  simp [nextBoundGraph,nextBound,(Program.impl (V:=V) nextBoundP).spec.iff]

end PropSnd.NumeralRule.PositiveHistory
