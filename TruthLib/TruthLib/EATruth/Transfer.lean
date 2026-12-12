import TruthLib.EATruth.FromSatisfaction
import TruthLib.EAPaperSeedReadout
import TruthLib.EAPaperNameClosingFusion
import TruthLib.EAPaperTruthGuarded

/-! Direct transfer between the two witness conventions on the same EA
reduct, without constructing a satisfaction predicate.
The input T is *not* assumed regular or subject to any induction scheme. -/
namespace TruthLib.EATruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperLanguage EAPaperTransferRoot EAPaperTruthGuarded EAPaperTruthRead
open EAPaperSeedReadout EAPaperRawConstructorCuts

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Factor the direct formula, for either target, through literal
source closure. Valid for every predicate, including on malformed inputs. -/
theorem rebaseTruth_profile (closed target : Bool) (T : V → Prop) (s : V) :
    (rebaseTruth target).Eval (s := paperStructure (fun v => T (v 0))) ![s] Empty.elim ↔
      compiledTruth (profile closed T) target s := by
  rw [rebaseTruth_eval, rebaseGraph_eq_profile T closed target (fun h _ _ => Jnum_ex_iff h)]
  exact (compiledTruth_eq_profile closed target T s).symm

/-- Only source *sentences* are queried. The conclusion covers all
target inputs, not only the well-formed ones. -/
theorem rebaseTruth_congr (target : Bool) {T U : V → Prop}
    (h : ∀ z, EAPaperRawCT.SentenceWord z → (T z ↔ U z)) (s : V) :
    (rebaseTruth target).Eval (s := paperStructure (fun v => T (v 0))) ![s] Empty.elim ↔
    (rebaseTruth target).Eval (s := paperStructure (fun v => U (v 0))) ![s] Empty.elim := by
  rw [rebaseTruth_profile false, rebaseTruth_profile false target U]
  have he : profile false T = profile false U := by
    funext p a
    apply propext
    exact exists_congr fun hp => h _ (close_sent hp (seed false (EA.znth a 0)))
  rw [he]

/-- For each target convention one fixed parameter-free formula
works for both sources. This redefines truth, not the witness set of
the same predicate. No identification of co-valued names is used. -/
theorem rebaseTruth_CT (closed target : Bool) {T : V → Prop} (ct : RawCT closed T) :
    RawCT target (fun s =>
      (rebaseTruth target).Eval (s := paperStructure (fun v => T (v 0))) ![s] Empty.elim) := by
  let ac := arithmeticClosing (V := V) closed
  exact rawCT_of_compiler (rebaseTruth_profile closed target T)
    (profile_compiledTruth_guardedCT ct ac.toCloseEquations target
      (EAPaperTruthDisquotation.fixedGraphs ct ac target))

theorem numeralOfTruth_profile (closed : Bool) (T : V → Prop) (s : V) :
    numeralOfTruth.Eval (s := paperStructure (fun v => T (v 0))) ![s] Empty.elim ↔
      compiledTruth (profile closed T) false s :=
  rebaseTruth_profile closed false T s

/-- Original numeral intermediate in the proof of Paper III. -/
theorem numeralOfTruth_CT (closed : Bool) {T : V → Prop} (ct : RawCT closed T) :
    RawCT false (fun s =>
      numeralOfTruth.Eval (s := paperStructure (fun v => T (v 0))) ![s] Empty.elim) :=
  rebaseTruth_CT closed false ct

end TruthLib.EATruth
