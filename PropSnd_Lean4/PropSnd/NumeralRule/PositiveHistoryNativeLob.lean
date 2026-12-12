import PropSnd.NumeralRule.PositiveHistoryNativeD1
import PropSnd.NumeralRule.PositiveHistoryD3NativeInduction
import PropSnd.NumeralRule.NativeLobRankZero

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open NativeLobDiagonalSyntax NativeLobDiagonalProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance nativeVectorLobDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V

/-- Precisely the remaining D2 ordinary PA checker obligation. -/
def LiteralVectorD2 (i K : V) : Prop :=
  let r := Internal.atCode vectorNamedProvability i K
  ∀ p q, Sent p → Sent q →
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (imp (r (imp p q)) (imp (r p) (r q))))

open private F F_iff F_imp F_neg from PropSnd.NumeralRule.NativeLobRankZero in
open private diagLeft diagRight distributedMP bot bot_false from PropSnd.NumeralRule.NativeLobRankZero in
set_option maxHeartbeats 1600000 in
theorem native_vector_lob_of_d2 (i K : V) (D2 : LiteralVectorD2 i K) :
    let r := Internal.atCode vectorNamedProvability i K
    let b := Code.neg (Code.eqn 0 0)
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (imp (r (imp (r b) b)) (r b))) := by
  classical
  let b : V := bot
  let r := Internal.atCode vectorNamedProvability i K
  let l := diagSentence vectorNamedProvability i K
  let s := imp (r b) b
  let z := imp (r l) b
  let X := F (r l)
  let Y := F (r b)
  have hb : Sent b := sentNeg _ sentZeroEq
  have hl : Sent l := sent_diagSentence vectorNamedProvability i K
  have hz : Sent z := sentImp _ _ (Internal.sent_atCode _ _ _ _) hb
  have hs : Sent s := sentImp _ _ (Internal.sent_atCode _ _ _ _) hb
  have hL : 𝓣open ⊢ F l ⭤ ∼X := by
    have h := (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)
      (σ:=F (iffCode l (Code.neg (r l))))).mpr
      (diagonal_internal vectorNamedProvability i K)
    rw [F_iff l (Code.neg (r l)),F_neg (r l)] at h
    exact h
  have d1 (p : V) (hp : Sent p) (h : 𝓣open ⊢ F p) : 𝓣open ⊢ F (r p) := by
    have hc := (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mp h
    exact (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mpr (native_d1_all i K p hp hc)
  have d2 (p q : V) (hp : Sent p) (hq : Sent q) : 𝓣open ⊢ F (r (imp p q)) ➝ F (r p) ➝ F (r q) := by
    have h := (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)
      (σ:=F (imp (r (imp p q)) (imp (r p) (r q))))).mpr (D2 p q hp hq)
    simpa only [F_imp] using h
  have hLeft : 𝓣open ⊢ F (imp l z) := by
    rw [F_imp l z,F_imp (r l) b]
    exact diagLeft hL
  have hR : 𝓣open ⊢ X ➝ F (r z) :=
    d2 l z hl hz ⨀! d1 _ (sentImp _ _ hl hz) hLeft
  have h3 : 𝓣open ⊢ X ➝ F (r (r l)) := by
    rw [←F_imp]
    exact (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mpr (native_d3Literal_all i K l)
  have hXY : 𝓣open ⊢ X ➝ Y :=
    distributedMP hR h3 (d2 (r l) b (Internal.sent_atCode _ _ _ _) hb)
  have hS : 𝓣open ⊢ F (imp s l) := by
    rw [F_imp s l,F_imp (r b) b]
    exact diagRight hL hXY bot_false
  have hSX : 𝓣open ⊢ F (r s) ➝ X :=
    d2 s l hs hl ⨀! d1 _ (sentImp _ _ hs hl) hS
  have hEnd : 𝓣open ⊢ F (imp (r s) (r b)) := by
    rw [F_imp]
    exact C!_trans hSX hXY
  change (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (imp (r s) (r b)))
  exact (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mp hEnd

end
end PropSnd.NumeralRule.PositiveHistory
