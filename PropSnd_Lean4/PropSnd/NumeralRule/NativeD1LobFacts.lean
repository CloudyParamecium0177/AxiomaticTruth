import PropSnd.NumeralRule.NativeD1LobSides
import PropSnd.NumeralRule.PositiveHistoryNativeD2

/-! Arithmetic input to the two fixed D1 coefficients. This file proves
only PA proof *existence* for the unboxed left and right sentences; the
generated certificates used in the final splice target their boxes. -/
namespace PropSnd.NumeralRule.NativeD1LobFacts
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness
open NamedEncode WitnessVectorBase PositiveHistory NativeLobOpaqueDiagonal
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V

attribute [local irreducible] opaqueDiag vectorNamedProvability
open private F F_iff F_imp F_neg diagLeft diagRight distributedMP bot bot_false
  from PropSnd.NumeralRule.NativeLobRankZero

theorem sides_exist (i K : V) :
    let r := Internal.atCode vectorNamedProvability i K
    let b := Code.neg (Code.eqn (0:V) 0)
    let l := opaqueDiag vectorNamedProvability i K
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (imp l (imp (r l) b))) ∧
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (imp (imp (r b) b) l)) := by
  classical
  let b : V := bot
  let r := Internal.atCode vectorNamedProvability i K
  let l := opaqueDiag vectorNamedProvability i K
  let s := imp (r b) b
  let z := imp (r l) b
  let X := F (r l)
  let Y := F (r b)
  have hb : Sent b := sentNeg _ sentZeroEq
  have hl : Sent l := opaqueDiag_sent vectorNamedProvability i K
  have hz : Sent z := sentImp _ _ (Internal.sent_atCode _ _ _ _) hb
  have hL : 𝓣open ⊢ F l ⭤ ∼X := by
    have d := diagonalProofP_checked vectorNamedProvability i K
    rw [diagonalTargetP_exact] at d
    have h := (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)
      (σ:=F (iffCode l (Code.neg (r l))))).mpr ⟨_,d⟩
    rw [F_iff l (Code.neg (r l)),F_neg (r l)] at h
    exact h
  have d2 (p q : V) (hp : Sent p) (hq : Sent q) : 𝓣open ⊢ F (r (imp p q)) ➝ F (r p) ➝ F (r q) := by
    have h := (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)
      (σ:=F (imp (r (imp p q)) (imp (r p) (r q))))).mpr (literalVectorD2_all i K p q hp hq)
    simpa only [F_imp] using h
  have hLeft : 𝓣open ⊢ F (imp l z) := by
    rw [F_imp l z,F_imp (r l) b]
    exact diagLeft hL
  have leftPr := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp hLeft
  have hR : 𝓣open ⊢ X ➝ F (r z) :=
    d2 l z hl hz ⨀! (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)
      (σ:=F (r (imp l z)))).mpr (native_d1_all i K _ (sentImp _ _ hl hz) leftPr)
  have h3 : 𝓣open ⊢ X ➝ F (r (r l)) := by
    rw [←F_imp]
    exact (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mpr (native_d3Literal_all i K l)
  have hXY : 𝓣open ⊢ X ➝ Y :=
    distributedMP hR h3 (d2 (r l) b (Internal.sent_atCode _ _ _ _) hb)
  have hS : 𝓣open ⊢ F (imp s l) := by
    rw [F_imp s l,F_imp (r b) b]
    exact diagRight hL hXY bot_false
  exact ⟨leftPr,(tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mp hS⟩

open NativeD1Wire (IsTheoremFamily lobL lobR lobL_sent lobR_sent lobL_exact lobR_exact)

attribute [local irreducible] lobL lobR

theorem left_family : IsTheoremFamily (lobL vectorNamedProvability) := by
  intro M _ _ i K
  refine And.intro (lobL_sent vectorNamedProvability i K) ?_
  rw [lobL_exact]
  exact (sides_exist i K).1

theorem right_family : IsTheoremFamily (lobR vectorNamedProvability) := by
  intro M _ _ i K
  refine And.intro (lobR_sent vectorNamedProvability i K) ?_
  rw [lobR_exact]
  exact (sides_exist i K).2
end
end PropSnd.NumeralRule.NativeD1LobFacts
