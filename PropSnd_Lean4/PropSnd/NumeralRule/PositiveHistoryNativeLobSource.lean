import PropSnd.NumeralRule.PositiveHistoryNativeLob
import PropSnd.NumeralRule.WitnessVectorSound
import PropSnd.NumeralRule.PositiveHistoryInitialLob

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Arithmetic.Object
open PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
noncomputable local instance nativeLobSourceDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Exact closed native PA to named source reflection, with empty vector
theory. In particular the ordinary proof of the Löb implication is
reflected as an implication, not as an assertion of its antecedent. -/
theorem truth_native_vector_lob_of_d2 {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    (i K : V) (D2 : LiteralVectorD2 i K) :
    let r := Internal.atCode vectorNamedProvability i K
    let b := Code.neg (Code.eqn 0 0)
    T (r (Code.imp (r b) b)) → T (r b) := by
  let r := Internal.atCode vectorNamedProvability i K
  let b : V := Code.neg (Code.eqn 0 0)
  let p := r (Code.imp (r b) b)
  let q := r b
  have hp : Sent p := Internal.sent_atCode _ _ _ _
  have hq : Sent q := Internal.sent_atCode _ _ _ _
  have hP : (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Code.imp p q)) :=
    native_vector_lob_of_d2 i K D2
  obtain ⟨d,hd⟩ := hP
  have hV : VBase (0:V) (Code.imp p q) := (vector_base_iff _ _).mpr
    ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩
  have ht : T (Code.imp p q) :=
    vector_named_finite_reflection ct (by simp) (sentImp _ _ hp hq) hV
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  exact (cl.toAtomBool.impl hp hq).mp ht

set_option maxHeartbeats 1500000 in
theorem initialLob_of_literal_d2 {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0)
    (p z a : V) (D2 : LiteralVectorD2 (a+1) (vectorPrefixTheory p z)) :
    InitialLob T p z a := by
  dsimp only [InitialLob]
  rw [Parity.q_exact,FreeGenerator.atCode_eq]
  exact truth_native_vector_lob_of_d2 ct (a+1) (vectorPrefixTheory p z) D2

end
end PropSnd.NumeralRule.PositiveHistory
