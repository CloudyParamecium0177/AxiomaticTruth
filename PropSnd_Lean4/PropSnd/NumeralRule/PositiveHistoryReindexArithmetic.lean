
import PropSnd.NumeralRule.PositiveHistoryCodedTrace
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def stateK (c : V) : V := π₁ (π₂ (π₂ c))
noncomputable def stateB (c : V) : V := π₁ (π₂ (π₂ (π₂ c)))
noncomputable def stateE (c : V) : V := π₂ (π₂ (π₂ (π₂ c)))
noncomputable def incomingV (c : V) : V := π₁ (π₂ (stateE c))

/-- Compile the outgoing table at each row from the next row's
incoming evidence, using the independently chosen terminal table at
the last row. No search or truth oracle is used here. -/
def reindexRowP : Program :=
  let h := Program.fst Program.par
  let vFinal := Program.snd Program.par
  let i := Program.k
  let ip := .plus i .one
  let c := .entry h i
  let next := .entry h ip
  let K := .fst (.snd (.snd c))
  let b := .fst (.snd (.snd (.snd c)))
  let evidence := .snd (.snd (.snd (.snd next)))
  let nextV := .fst (.snd evidence)
  let v := .condEq (.testLt ip (.length h)) .one nextV vFinal
  .pair K (.pair b v)

def reindexHistoryP : Program :=
  .table reindexRowP (.length (.fst .arg)) .arg

noncomputable def reindexHistory (h terminal : V) : V := reindexHistoryP.eval ⟪h,terminal⟫

theorem reindexHistory_len (h terminal : V) : len (reindexHistory h terminal) = len h := by
  simp [reindexHistory,reindexHistoryP,table_eval,Program.len_tab]

theorem reindexHistory_entry (h terminal i : V) (hi : i < len h) :
    nth (reindexHistory h terminal) i =
      ⟪stateK (nth h i),⟪stateB (nth h i),
        if i+1 < len h then incomingV (nth h (i+1)) else terminal⟫⟫ := by
  unfold reindexHistory reindexHistoryP
  simp only [table_eval,Program.eval_length,Program.eval_fst,Program.eval_arg,pi₁_pair]
  rw [Program.tab_entry _ _ _ _ hi]
  by_cases hp : i+1 < len h
  · simp [reindexRowP,Program.k,Program.par,stateK,stateB,stateE,incomingV,hp]
  · simp [reindexRowP,Program.k,Program.par,stateK,stateB,hp]

theorem reindexHistory_primrec : Primrec (Native.run reindexHistoryP) := Native.run_primrec _

end PropSnd.NumeralRule.PositiveHistory
