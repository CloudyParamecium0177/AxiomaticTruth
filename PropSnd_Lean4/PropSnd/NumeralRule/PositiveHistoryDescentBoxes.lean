import PropSnd.NumeralRule.PositiveHistoryDescentProgram
import PropSnd.NumeralRule.PositiveHistoryBadRankCode
import PropSnd.NumeralRule.PositiveHistoryBoxMajorant
import PropSnd.NumeralRule.PositiveHistoryVectorParity

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option allowUnsafeReducibility true
attribute [local irreducible] descentMatrixP badRankCodeP

def firstDescentPayloadP : Program := .pair (.neg (.eqn .zero .zero)) .arg

theorem firstDescentPayloadP_exact (u : V) :
    firstDescentPayloadP.eval u = ⟪Code.neg (Code.eqn 0 0),u⟫ := by
  simp only [firstDescentPayloadP,Program.neg,Program.eqn,Program.tag,Program.eval_constant,
    Program.eval_pair,Program.eval_plus,Program.eval_times,Program.eval_zero,Program.eval_arg,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero,Code.neg,Code.eqn]

/-- Slots [p,z,i,u,0,0], where i is the predecessor of the initial
failed rank. Its first successor request uses i−1 to lower once. -/
noncomputable def descentFirstBoxP : Program :=
  let p := Program.fst .arg
  let z := Program.fst (.snd .arg)
  let i := Program.fst (.snd (.snd .arg))
  let u := Program.fst (.snd (.snd (.snd .arg)))
  let K := Program.call vectorPrefixTheoryP (.pair p z)
  let v := Program.call firstDescentPayloadP u
  let w' := Program.fst v
  let m' := Program.snd v
  let Q := Program.exQ .one (.call descentMatrixP (.pair K (.pair (.minus i .one) (.pair w' m'))))
  maxP w' (maxP m' Q)

theorem descentFirstBoxP_exact (p z i u x y : V) :
    descentFirstBoxP.eval (boxInput p z i u x y) =
      max (Code.neg (Code.eqn (0:V) 0))
        (max u (exQ 1 (descentMatrix (vectorPrefixTheory p z) (i-1) u))) := by
  simp [descentFirstBoxP,boxInput,firstDescentPayloadP_exact,descentMatrixP_exact,vectorPrefixTheory,
    Program.exQ,Program.neg,Program.allQ,Program.tag,Code.exQ,Code.neg,Code.allQ]

/-- Slots [p,z,i,w,m,u]. A request returns one paired numeral u;
this code bounds both decoded objects and the entire next request. -/
noncomputable def descentNextBoxP : Program :=
  let p := Program.fst .arg
  let z := Program.fst (.snd .arg)
  let i := Program.fst (.snd (.snd .arg))
  let w := Program.fst (.snd (.snd (.snd .arg)))
  let m := Program.fst (.snd (.snd (.snd (.snd .arg))))
  let u := Program.snd (.snd (.snd (.snd (.snd .arg))))
  let K := Program.call vectorPrefixTheoryP (.pair p z)
  let v := Program.call descentPayloadP (.pair i (.pair w (.pair m u)))
  let w' := Program.fst v
  let m' := Program.snd v
  let Q := Program.exQ .one (.call descentMatrixP (.pair K (.pair (.minus i .one) (.pair w' m'))))
  maxP w' (maxP m' Q)

theorem descentNextBoxP_exact (p z i w m u : V) :
    descentNextBoxP.eval (boxInput p z i w m u) =
      max (replace 0 (num (π₁ u)) m)
        (max (π₂ u) (exQ 1 (descentMatrix (vectorPrefixTheory p z) (i-1) (π₂ u)))) := by
  simp [descentNextBoxP,boxInput,descentPayloadP_exact,descentMatrixP_exact,vectorPrefixTheory,
    Program.exQ,Program.neg,Program.allQ,Program.tag,Code.exQ,Code.neg,Code.allQ]

/-- Slots [p,z,i,w,m,0] for bounded collection of the *coded* single
BadRank truth-answer test used by ordinary PA induction. -/
noncomputable def descentBadCodeBoxP : Program :=
  let p := Program.fst .arg
  let z := Program.fst (.snd .arg)
  let i := Program.fst (.snd (.snd .arg))
  let w := Program.fst (.snd (.snd (.snd .arg)))
  let m := Program.fst (.snd (.snd (.snd (.snd .arg))))
  let K := Program.call vectorPrefixTheoryP (.pair p z)
  .call badRankCodeP (.pair K (.pair i (.pair w m)))

theorem descentBadCodeBoxP_exact (p z i w m x : V) :
    descentBadCodeBoxP.eval (boxInput p z i w m x) = badRankCode (vectorPrefixTheory p z) i w m := by
  simp [descentBadCodeBoxP,boxInput,badRankCodeP_exact,vectorPrefixTheory]

theorem descentFirstBox_dominated (ps : List Program) (mem : descentFirstBoxP ∈ ps)
    (p z i u b g : V) (hp : p ≤ max b g) (hz : z ≤ max b g) (hi : i ≤ max b g) (hu : u ≤ max b g) :
    let a := (boxedMajorantP ps).eval ⟪b,g⟫
    Code.neg (Code.eqn (0:V) 0) ≤ a ∧ u ≤ a ∧
      exQ 1 (descentMatrix (vectorPrefixTheory p z) (i-1) u) ≤ a := by
  have hh := boxedMajorant_bounds ps mem b g p z i u 0 0 hp hz hi hu (zero_le _) (zero_le _)
  rw [descentFirstBoxP_exact] at hh
  exact ⟨(le_max_left _ _).trans hh, (le_max_left _ _).trans ((le_max_right _ _).trans hh),
    (le_max_right _ _).trans ((le_max_right _ _).trans hh)⟩

theorem descentNextBox_dominated (ps : List Program) (mem : descentNextBoxP ∈ ps)
    (p z i w m u b g : V) (hp : p ≤ max b g) (hz : z ≤ max b g) (hi : i ≤ max b g)
    (hw : w ≤ max b g) (hm : m ≤ max b g) (hu : u ≤ max b g) :
    let a := (boxedMajorantP ps).eval ⟪b,g⟫
    replace 0 (num (π₁ u)) m ≤ a ∧ π₂ u ≤ a ∧
      exQ 1 (descentMatrix (vectorPrefixTheory p z) (i-1) (π₂ u)) ≤ a := by
  have hh := boxedMajorant_bounds ps mem b g p z i w m u hp hz hi hw hm hu
  rw [descentNextBoxP_exact] at hh
  exact ⟨(le_max_left _ _).trans hh, (le_max_left _ _).trans ((le_max_right _ _).trans hh),
    (le_max_right _ _).trans ((le_max_right _ _).trans hh)⟩

theorem descentBadCodeBox_dominated (ps : List Program) (mem : descentBadCodeBoxP ∈ ps)
    (p z i w m b g : V) (hp : p ≤ max b g) (hz : z ≤ max b g) (hi : i ≤ max b g)
    (hw : w ≤ max b g) (hm : m ≤ max b g) :
    badRankCode (vectorPrefixTheory p z) i w m ≤ (boxedMajorantP ps).eval ⟪b,g⟫ := by
  have hh := boxedMajorant_bounds ps mem b g p z i w m 0 hp hz hi hw hm (zero_le _)
  rwa [descentBadCodeBoxP_exact] at hh

end PropSnd.NumeralRule.PositiveHistory
