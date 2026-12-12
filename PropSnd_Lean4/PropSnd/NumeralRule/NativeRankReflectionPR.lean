import PropSnd.NumeralRule.NativeLobCompletePR
import PropSnd.NumeralRule.NativeDeductiveDirections
import PropSnd.NumeralRule.NativeStepProgram
import PropSnd.NumeralRule.PositiveHistoryVectorParityCT0
import PropSnd.NumeralRule.PositiveHistoryNegativeStep
import PropSnd.NumeralRule.PositiveHistorySourceCoding

/-! Read literal generated PA proofs at internal indices. Only the
*outer* PA proof has an empty premise vector. The D inside each rank
formula is the original numerical parameter and is not emptied. -/
namespace PropSnd.NumeralRule.NativeRankSource
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Arithmetic.Object
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PositiveHistory WitnessVectorBase NamedEncode FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

/-- Reflection is applied to the displayed conditional, never to its antecedent. -/
theorem checked_imp {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    {p q d : V} (hp : Sent p) (hq : Sent q)
    (hd : Proof 0 d (encodeFormula (Code.imp p q))) :
    T p → T q := by
  have hV : VBase (0:V) (Code.imp p q) := (vector_base_iff _ _).mpr
    ⟨d,native_PA_proof_in_extension ((proof_empty _ _).mp hd)⟩
  have ht : T (Code.imp p q) :=
    vector_named_finite_reflection ct (by simp) (sentImp _ _ hp hq) hV
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  exact (cl.toAtomBool.impl hp hq).mp ht

attribute [local irreducible] vectorNamedProvability NativeD1Wire.fullLobP
  NativeDeductive.dirProof NativeD2Literal.proofP

theorem lob {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0) (i D : V) :
    let R := Internal.atCode vectorNamedProvability i D
    let b := Code.neg (Code.eqn 0 0)
    T (R (Code.imp (R b) b)) → T (R b) := by
  dsimp only
  exact checked_imp ct (Internal.sent_atCode _ _ _ _) (Internal.sent_atCode _ _ _ _)
    (NativeD1Wire.fullLobP_checked i D)

theorem deduct {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    (i D v w : V) (hv : Sent v) (hw : Sent w) :
    T (Internal.atCode vectorNamedProvability i (concat D v) w) →
    T (Internal.atCode vectorNamedProvability i D (Code.imp v w)) :=
  checked_imp ct (Internal.sent_atCode _ _ _ _) (Internal.sent_atCode _ _ _ _)
    (NativeDeductive.forward_checked i D v w hv hw)

theorem distribute {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    (i D v w : V) (hv : Sent v) (hw : Sent w) :
    let R := Internal.atCode vectorNamedProvability i D
    T (R v) → T (R (Code.imp v w)) → T (R w) := by
  dsimp only
  let R := Internal.atCode vectorNamedProvability i D
  have hs (u : V) : Sent (R u) := Internal.sent_atCode _ _ _ _
  have h : T (R (Code.imp v w)) → T (Code.imp (R v) (R w)) :=
    checked_imp ct (hs _) (sentImp _ _ (hs v) (hs w))
      (NativeD2Literal.proof_checked i D v w hv hw)
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  intro hv' hi
  exact (cl.toAtomBool.impl (hs v) (hs w)).mp (h hi) hv'

/-- The one independent adjacent-rank implication. Keeping it separate
allows both the direct truth proof and a checker-certified STEP to be
used with the same source argument. -/
def Adjacent (T : V → Prop) : Prop :=
  ∀ D a : V, T (Code.neg (Parity.q vectorNamedProvability D a)) →
    T (Internal.atCode vectorNamedProvability (a+1) D
      (Code.neg (Parity.q vectorNamedProvability D a)))

theorem adjacent_by_truth {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0) : Adjacent T := by
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  exact fun D a => parity_literal_step cl θ D a

theorem adjacent_by_program {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    (gen : Program) (h : (𝗣𝗔 : ArithmeticTheory) ⊢
      NativeStepProgram.stepVerification vectorNamedProvability gen) :
    Adjacent T := by
  intro D a
  let b : V := Code.neg (Code.eqn 0 0)
  have checked := (NativeStepProgram.models_stepVerification (V:=V) vectorNamedProvability gen).mp
    (models_of_provable (inferInstance : V ⊧ₘ* 𝗣𝗔) h) a D b (sentNeg _ sentZeroEq)
  rw [NativeStepProgram.stepTargetProgram_exact] at checked
  rw [Parity.q_exact,FreeGenerator.atCode_eq]
  exact checked_imp ct (sentNeg _ (Internal.sent_atCode _ _ _ _)) (Internal.sent_atCode _ _ _ _)
    ((proof_empty _ _).mpr checked)

end
end PropSnd.NumeralRule.NativeRankSource
