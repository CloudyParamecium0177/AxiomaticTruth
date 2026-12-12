import PropSnd.NumeralRule.NativeModusPonensPR
import PropSnd.NumeralRule.SingleDeductionExactPR
import PropSnd.NumeralRule.NamedFormulaProgram
import PropSnd.NumeralRule.WitnessVectorBase

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open PropSnd.NumeralRule.FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Code-level composition of already checked native PA implications.
Input ⟪p,q,r,d(p→q),d(q→r)⟫. It uses only the same proof checker. -/
def nativeLobComposeP : Program :=
  let p := Program.fst .arg
  let q := Program.fst (.snd .arg)
  let r := Program.fst (.snd (.snd .arg))
  let d := Program.fst (.snd (.snd (.snd .arg)))
  let e := Program.snd (.snd (.snd (.snd .arg)))
  let qproof := Program.call reverseDeductionProgram (.pair d (.pair p q))
  let rproof := Program.call mpProofProgram (.pair q (.pair r (.pair e qproof)))
  .call exactDeductionProgram (.pair rproof (.pair p r))

theorem nativeLobComposeP_primrec : Primrec (Native.run nativeLobComposeP) :=
  Native.run_primrec _

set_option maxHeartbeats 1100000 in
theorem nativeLobComposeP_checked {p q r d e : V}
    (hp : IsFormula ℒₒᵣ p) (hq : IsFormula ℒₒᵣ q) (hr : IsFormula ℒₒᵣ r)
    (hfix : shift ℒₒᵣ (neg ℒₒᵣ p) = neg ℒₒᵣ p)
    (h₁ : Proof 0 d (neg ℒₒᵣ p ^⋎ q)) (h₂ : Proof 0 e (neg ℒₒᵣ q ^⋎ r)) :
    Proof 0 (nativeLobComposeP.eval ⟪p,q,r,d,e⟫) (neg ℒₒᵣ p ^⋎ r) := by
  have hz : Seq (0:V) := by simpa only [emptyset_def] using (seq_empty (V:=V))
  have hq' : Proof ((0:V) ⁀' p) (reverseDeductionCode p q d) q :=
    reverseDeductionCode_ok hz hp hq h₁
  have he : Proof ((0:V) ⁀' p) e (neg ℒₒᵣ q ^⋎ r) :=
    ⟨h₂.1,derivation_extend (fun _ h => (not_listed_empty _ h).elim) h₂.2⟩
  have hr' : Proof ((0:V) ⁀' p) (mpProofProgram.eval ⟪q,r,e,reverseDeductionCode p q d⟫) r :=
    mpProofProgram_checked hq hr he hq'
  have H := exactDeductionCode_ok hz hp hfix hr hr'
  simpa only [nativeLobComposeP,reverseDeductionCode,exactDeductionCode,
    Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,
    pi₁_pair,pi₂_pair] using H

/-- Exact original Löb target from i, K, L and already checked two
intermediate proof codes. This is only the last assembler, not the
recursive generator of D1/D2/D3/diagonal certificates. -/
def nativeLobTailP : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let L := Program.fst (.snd (.snd .arg))
  let d := Program.fst (.snd (.snd (.snd .arg)))
  let e := Program.snd (.snd (.snd (.snd .arg)))
  let bot := Program.neg (.eqn .zero .zero)
  let atR := fun w => Program.call (Internal.atProgram vectorNamedProvability) (.pair i (.pair K w))
  let enc := fun x => Program.call encodeFormulaP x
  let p := enc (atR (Program.imp (atR bot) bot))
  let q := enc (atR L)
  let r := enc (atR bot)
  .call nativeLobComposeP (.pair p (.pair q (.pair r (.pair d e))))

theorem nativeLobTailP_primrec : Primrec (Native.run nativeLobTailP) :=
  Native.run_primrec _

set_option maxHeartbeats 1200000 in
theorem nativeLobTailP_exact (i K L d e : V) :
    let b := Code.neg (Code.eqn 0 0)
    let R := Internal.atCode vectorNamedProvability i K
    nativeLobTailP.eval ⟪i,K,L,d,e⟫ =
      nativeLobComposeP.eval
        ⟪encodeFormula (R (imp (R b) b)),encodeFormula (R L),encodeFormula (R b),d,e⟫ := by
  simp only [nativeLobTailP,encodeFormulaP_exact,interp_imp,Program.eval_call,
    Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_zero,
    pi₁_pair,pi₂_pair,interp_neg,interp_eqn,Internal.eval_atProgram]

theorem nativeLobTailP_checked {i K L d e : V} :
    let b := Code.neg (Code.eqn 0 0)
    let R := Internal.atCode vectorNamedProvability i K
    Proof 0 d (encodeFormula (imp (R (imp (R b) b)) (R L))) →
    Proof 0 e (encodeFormula (imp (R L) (R b))) →
    Proof 0 (nativeLobTailP.eval ⟪i,K,L,d,e⟫) (encodeFormula (imp (R (imp (R b) b)) (R b))) := by
  let b : V := Code.neg (Code.eqn 0 0)
  let R := Internal.atCode vectorNamedProvability i K
  let p := R (imp (R b) b)
  let q := R L
  let r := R b
  change Proof 0 d (encodeFormula (imp p q)) → Proof 0 e (encodeFormula (imp q r)) →
    Proof 0 (nativeLobTailP.eval ⟪i,K,L,d,e⟫) (encodeFormula (imp p r))
  intro h₁ h₂
  rw [nativeLobTailP_exact]
  have hp : shift ℒₒᵣ (neg ℒₒᵣ (encodeFormula p)) = neg ℒₒᵣ (encodeFormula p) := by
    rw [shift_neg (L:=ℒₒᵣ) (encode_signed p).1,encodeFormula_closed_shift (Internal.sent_atCode _ _ _ _)]
  rw [encode_imp,(encode_signed p).2.2] at h₁ ⊢
  rw [encode_imp,(encode_signed q).2.2] at h₂
  exact nativeLobComposeP_checked (encode_signed p).1 (encode_signed q).1 (encode_signed r).1 hp h₁ h₂

end
end PropSnd.NumeralRule.PositiveHistory
