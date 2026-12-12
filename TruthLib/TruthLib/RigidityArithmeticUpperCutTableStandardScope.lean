import TruthLib.RigidityArithmeticUpperCutTableRank
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open SatBlock
set_option linter.style.haveILetI false
open InternalPrefix.Merge.Normalize
set_option maxHeartbeats 900000
set_option maxRecDepth 1400

theorem lowRank_quote_subst {n : ℕ} (φ : ArithmeticSemisentence n) :
    ∀ {m w : M}, IsSemitermVec ℒₒᵣ (n:M) m w → LowRank m (subst ℒₒᵣ w (⌜φ⌝ : M)) := by
  induction φ using FirstOrder.Semiformula.rec' with
  | hverum =>
    intro m w _
    rw [Sentence.quote_verum]
    apply lowRank_bounded <;> simp
  | hfalsum =>
    intro m w _
    rw [Sentence.quote_falsum]
    apply lowRank_bounded <;> simp
  | hrel R v =>
    intro m w hw
    have hp := (Language.IsSemisentence.quote (V:=M) (FirstOrder.Semiformula.rel R v)).isSemiformula
    apply lowRank_bounded (hp.subst hw)
    apply IsBounded.subst hw hp
    exact (isBounded_quote_iff _).mpr (by simp)
  | hnrel R v =>
    intro m w hw
    have hp := (Language.IsSemisentence.quote (V:=M) (FirstOrder.Semiformula.nrel R v)).isSemiformula
    apply lowRank_bounded (hp.subst hw)
    apply IsBounded.subst hw hp
    exact (isBounded_quote_iff _).mpr (by simp)
  | hand p q ihp ihq =>
    intro m w hw
    rw [Sentence.quote_and,substs_and (by simp) (by simp)]
    exact lowRank_boolean true (ihp hw) (ihq hw)
  | hor p q ihp ihq =>
    intro m w hw
    rw [Sentence.quote_or,substs_or (by simp) (by simp)]
    exact lowRank_boolean false (ihp hw) (ihq hw)
  | hall p ih =>
    intro m w hw
    rw [Sentence.quote_all,substs_all (by simp)]
    exact lowRank_all (ih (by simpa only [Nat.cast_succ] using hw.qVec))
  | hexs p ih =>
    intro m w hw
    rw [Sentence.quote_ex,substs_ex (by simp)]
    exact lowRank_exs (ih (by simpa only [Nat.cast_succ] using hw.qVec))

theorem oldDiagram_std_scope {c : M} (hc : ∀ k : ℕ, (k:M) ≤ c)
    {n : ℕ} (φ : ArithmeticSemisentence n) {m w : M}
    (hw : IsSemitermVec ℒₒᵣ (n:M) m w) :
    SigmaPullback c m (subst ℒₒᵣ w (⌜φ⌝ : M)) :=
  lowRank_scope (lowRank_quote_subst φ hw) hc

end TruthLib.RigidityArithmeticUpper.CutLanguage
