import PropSnd.NumeralRule.NativeTraceDualModels

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.Witness Code PositiveHistory NativeExistential
open ATPortableBounded.GroundTrace NativeRankSource SlotDirectCutoff
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 6000
set_option maxHeartbeats 240000
attribute [local irreducible] chosenTest


open CountableWitness NamedEncode WitnessVectorBase PropSnd.Rigidity

/-- The counterexample in the primitive-existential grammar uses the
original marker, canonical prefix, first odd rank, and the exact dual
of the original separating code. -/
theorem dual_marked_reversal [Countable V] {S : V → Prop} {b : V} (hs : Marked S b) :
    ∃ z, nativeTruthPullback S (signedPrefix b z) ∧
      ∃ (U : V → Prop) (r : V), Reversal chosenTest U b z r ∧
        let T := pull U
        let T' := fun s => T (chosenDual.eval s)
        let e := dual (vectorSigma b z 1)
        (∀ typed : Bool, (expanded T).toStruc ⊧* theory typed ∧
          (expanded T').toStruc ⊧* theory typed) ∧
        Simul.Reg T ∧ Simul.Reg T' ∧
        Sent e ∧ (∀ n : ℕ, (n:V) < e) ∧ T e ∧ ¬ T' e := by
  obtain ⟨z,hz,U,hU,_,r,hr⟩ := of_trace_same_domain hs
  exact ⟨z,hz,U,r,hr,SingleTest.dual_reversal ((models_rigidityTheory _).mp hU).1 hr⟩

/-- The very same marked witness supplies the external no-hit fact. -/
theorem chosenTest_standard (h : Source) : ∀ n : ℕ, chosenTest.eval n ≠ 1 := by
  obtain ⟨W,r,pa,ct,S,b,hb⟩ := marked_source h
  obtain ⟨_,_,_,_,rev,_⟩ := dual_marked_reversal hb
  exact standard_of_least chosenTest rev.cutoff rev.least

theorem chosenDual_countable (h : Source) :
    ∃ (W : Type) (_ : ORingStructure W) (_ : W ⊧ₘ* 𝗣𝗔) (_ : Countable W) (T : W → Prop),
      let T' := fun s => T (chosenDual.eval s)
      (∀ t : Bool, (expanded T).toStruc ⊧* theory t ∧ (expanded T').toStruc ⊧* theory t) ∧
      Simul.Reg T ∧ Simul.Reg T' ∧
      ∃ e : W, Sent e ∧ (∀ n : ℕ, (n:W) < e) ∧ T e ∧ ¬ T' e := by
  obtain ⟨W,r,pa,ct,S,b,hb⟩ := marked_source h
  obtain ⟨z,_,U,_,_,models,reg,reg',hs,large,pos,neg⟩ := dual_marked_reversal hb
  exact ⟨W,r,pa,ct,pull U,models,reg,reg',dual (vectorSigma b z 1),hs,large,pos,neg⟩

theorem chosenDual_not_rigid (h : Source) (typed : Bool) :
    ¬ theory typed ⊢ rigiditySentence chosenDual :=
  SingleTest.not_rigid (ρ:=chosenDual) (chosenDual_countable h) typed


end
end PropSnd.NumeralRule.NativeTrace
