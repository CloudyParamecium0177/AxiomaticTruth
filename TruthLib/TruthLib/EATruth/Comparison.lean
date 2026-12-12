import TruthLib.EATruth.Composition
import TruthLib.EATruth.Transfer

/-!
# Direct and two-stage changes of witnesses

A CS-to-CT graph reads exactly one legal pair. The value obtained by
using the canonical closure of a unary formula at that pair is literally
the value of the formula on the numeral instance queried by rebaseTruth.
This does not make the two object-language expressions identical.
-/
namespace TruthLib.EASyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperNumeralSatisfaction EAPaperRawCT EAClosingQuantifierDense EASuccessorNumeral

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Dense closure and literal numeral substitution give *equal codes*
when x is the only possible free name, even if it is absent. -/
theorem denseClose_oneFree {p x : V} (hp : OneFree x p) (e : V) :
    denseClose p e = replaceName x p (numeralWord (EA.znth e x)) := by
  obtain ⟨n,hn⟩ := hp.1
  rw [denseClose_is_act hn]
  exact act_oneFree_eq_replaceName hp hn (EAClosingAssignment.replacement_local e)
    le_self_add (numeralWord_pos _) (dense_cap p e x)

end TruthLib.EASyntax

namespace TruthLib.EATruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open EAPaperTransferNodes EAPaperTransferRoot EAPaperTransferReadout
open EAPaperTransferSyntax EAPaperPredicateReadout EAPaperLanguage EAPaperDefinitionFormulas
open EAPaperTruthGuarded EAPaperSeedReadout EACanonicalDenseRead EAPaperInstanceGraphClosing

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Changing a binary relation off its legal domain does not affect
the paper's truth formula even at an illegal input. No CS law is used. -/
theorem truthFromSatisfaction_congr (target : Bool) {D E : V → V → Prop}
    (h : ∀ s a, Legal s a (root s) → (D s a ↔ E s a)) (s : V) :
    (paperTruthFromSatisfaction target).Eval
      (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim ↔
    (paperTruthFromSatisfaction target).Eval
      (s := paperStructure (fun v => E (v 0) (v 1))) ![s] Empty.elim := by
  rw [paperTruth_readout, paperTruth_readout]
  refine exists_congr fun i => exists_congr fun hs => h _ _ ?_
  let p := RootNode s i hs
  rw [← assign_seed_singleton (mask_Fword target p)]
  exact assign_legal (Fword target p).2

/-- For any source signature, any unary formula and any input, closing
then compiling equals compiling for the chosen target and applying that
formula at the literal numeral instance. No compositionality is assumed. -/
theorem truthOf_closeWith {k : ℕ} (R : (Fin k → V) → Prop) (φ : PF k 1)
    (target : Bool) (s : V) :
    (paperTruthFromSatisfaction target).Eval
      (s := paperStructure (fun v =>
        (closeWith φ).Eval (s := paperStructure R) ![v 0,v 1] Empty.elim)) ![s] Empty.elim ↔
    (rebaseTruth target).Eval
      (s := paperStructure (fun v => φ.Eval (s := paperStructure R) ![v 0] Empty.elim))
        ![s] Empty.elim := by
  let D := fun p a => (closeWith φ).Eval (s := paperStructure R) ![p,a] Empty.elim
  let P := fun p => φ.Eval (s := paperStructure R) ![p] Empty.elim
  rw [paperTruth_readout D target s, rebaseTruth_profile false target P s, compiledTruth_eq_profile]
  refine exists_congr fun i => exists_congr fun hs => ?_
  let p := RootNode s i hs
  let f := (Fword target p).1
  change (closeWith φ).Eval (s := paperStructure R) ![f,!⟦s⟧] Empty.elim ↔
    φ.Eval (s := paperStructure R)
      ![EAPaperTruthRead.close f (EAPaperTruthRead.seed false s).1] Empty.elim
  rw [← assign_seed_singleton (mask_Fword target p)]
  unfold f
  rw [closeWith_assign _ _ (Fword target p).2, EASyntax.denseClose_oneFree (Fword_oneFree target p),
    seed_read, EAPaperSeedClosing.seed_close false (Fword_oneFree target p)]

/-- Direct transfer agrees pointwise with going through *simple*
numeral closure. That closure is itself known to satisfy the CS clauses
when T satisfies numeral CT; the equality needs no such hypothesis. -/
theorem via_numeral_closure (T : V → Prop) (target : Bool) (s : V) :
    (paperTruthFromSatisfaction target).Eval
      (s := paperStructure (fun v => satisfactionOfNumeral.Eval
        (s := paperStructure (fun w => T (w 0))) ![v 0,v 1] Empty.elim)) ![s] Empty.elim ↔
    (rebaseTruth target).Eval (s := paperStructure (fun v => T (v 0))) ![s] Empty.elim := by
  rw [satisfactionOfNumeral, truthOf_closeWith]
  apply rebaseTruth_congr
  intro z _
  rfl

/-- With the *paper's* binary interpretation there is an extra, initial
normalization to numeral CT. It must not silently be cancelled. -/
theorem via_paper_satisfaction (T : V → Prop) (target : Bool) (s : V) :
    (paperTruthFromSatisfaction target).Eval
      (s := paperStructure (fun v => paperSatisfactionFromTruth.Eval
        (s := paperStructure (fun w => T (w 0))) ![v 0,v 1] Empty.elim)) ![s] Empty.elim ↔
    (rebaseTruth target).Eval
      (s := paperStructure (fun v => (rebaseTruth false).Eval
        (s := paperStructure (fun w => T (w 0))) ![v 0] Empty.elim)) ![s] Empty.elim := by
  exact (truthFromSatisfaction_congr target (fun p a _ => satisfaction_compose T p a) s).trans
    (truthOf_closeWith (fun w => T (w 0)) numeralOfTruth target s)

end TruthLib.EATruth
