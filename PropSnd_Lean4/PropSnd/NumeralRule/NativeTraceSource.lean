import PropSnd.NumeralRule.NativeRawPA

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open ATPortableBounded.GroundTrace
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V]
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000


open NativeRankSource
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PositiveHistory CountableWitness SlotDirectCutoff NamedEncode

def canonicalMark [V ⊧ₘ* 𝗣𝗔] (S : V → Prop) (b : V) : Prop := Marked S b

/-- Canonical numerals agree with the cast from the common source, by
ordinary induction on the external natural number only. -/
theorem marked_canonical [V ⊧ₘ* 𝗣𝗔] {S : V → Prop} {b : V} :
    ∀ (raw : NatCast V), @RawPA V _ _ _ _ _ raw →
      @Marked V _ _ _ _ _ raw S b → canonicalMark S b := by
  let canon : NatCast V := inferInstance
  intro raw hr h
  refine ⟨h.1,?_,h.2.2⟩
  intro n
  have e : ∀ m : Nat, @NatCast.natCast V raw m = @NatCast.natCast V canon m := by
    intro m
    induction m with
    | zero => exact hr.castZero.trans Nat.cast_zero.symm
    | succ m ih => exact (hr.castSucc m).trans ((congrArg (·+1) ih).trans (Nat.cast_succ m).symm)
  exact Eq.mp (congrArg (fun x : V => x < b) (e n)) (h.2.1 n)

theorem marked_source (h : Source) :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M ⊧ₘ* 𝗣𝗔) (_ : Countable M)
      (S : M → Prop) (b : M), Marked S b := by
  obtain ⟨M,z,o,a,m,l,c,ct,S,b,hr,hb⟩ := h
  letI : ORingStructure M := @ORingStructure.mk M ⟨z.ofNat⟩ ⟨o.ofNat⟩ a m l
  letI : M ⊧ₘ* 𝗣𝗔 := @raw_peano M _ c hr
  exact ⟨M,inferInstance,inferInstance,ct,S,b,marked_canonical c hr hb⟩

/-- The arithmetic, syntax, truth and marker conditions are precisely the
ones in the common proposition. No external language or checker remains. -/
theorem of_source (h : Source) : SelectedConclusion := by
  obtain ⟨M,r,ha,ct,S,b,hb⟩ := marked_source h
  exact of_trace hb

theorem source_reversal (h : Source) :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M ⊧ₘ* 𝗣𝗔) (_ : Countable M)
      (S : M → Prop) (b : M), Marked S b ∧
      ∃ z, nativeTruthPullback S (signedPrefix b z) ∧
        ∃ U : M → Prop, (expanded U).toStruc ⊧* rigidityTheory ∧
          (expanded fun s => U (chosenRho.eval s)).toStruc ⊧* rigidityTheory ∧
          ∃ r, Reversal chosenTest U b z r := by
  obtain ⟨M,r,ha,ct,S,b,hb⟩ := marked_source h
  exact ⟨M,r,ha,ct,S,b,hb,of_trace_same_domain hb⟩

end
end PropSnd.NumeralRule.NativeTrace
