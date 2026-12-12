import PropSnd.NumeralRule.NativeQuantifierTranspose
import PropSnd.NumeralRule.NativeAbstractionClosed
import PropSnd.NumeralRule.BaseDeductionSentence

/-! Exact terminal proof transformation used in the forward successor
case of (ded). This is a transformation of ordinary PA proof objects
inside that case, not yet quotation of the whole successor inference. -/
namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem encode_oldImp (v w : V) :
    encodeFormula (Code.imp v w) = neg ℒₒᵣ (encodeFormula v) ^⋎ encodeFormula w := by
  rw [encode_imp,(encode_signed v).2.2]

theorem encode_oldAll (x m : V) :
    encodeFormula (Code.allQ x m) = ^∀ (abstractFree 0 x (encodeFormula m)) := by
  simp [encodeFormula,formulaPair_allQ]

theorem encode_oldAllImp {v : V} (hv : Code.Sent v) (x m : V) :
    encodeFormula (Code.allQ x (Code.imp v m)) =
      FinitePAProof.transposeAntecedent (encodeFormula v) (abstractFree 0 x (encodeFormula m)) := by
  have h := (encode_signed v).1
  rw [encode_oldAll,encode_oldImp,abstractFree_or _ _ h.isUFormula.neg (encode_signed m).1.isUFormula,
    abstractFree_encoded_closed_neg hv]
  rfl

def successorTerminalCode (x v m w d : V) : V :=
  let V' := encodeFormula v
  let M := abstractFree 0 x (encodeFormula m)
  let B := ^∀ M
  let A := FinitePAProof.transposeAntecedent V' M
  let W := encodeFormula w
  let d' := FinitePAProof.exactDeductionCode V' (neg ℒₒᵣ B ^⋎ W) d
  let t := FinitePAProof.transposeProofCode V' M
  FinitePAProof.terminalTransposeCode A V' B W d' t

theorem successorTerminalCode_ok {K v m w d : V} (hk : Seq K) (hv : Code.Sent v) (x : V)
    (hd : FinitePAProof.Proof (encodePremises (K ⁀' v)) d
      (encodeFormula (Code.imp (Code.allQ x m) w))) :
    FinitePAProof.Proof (encodePremises K) (successorTerminalCode x v m w d)
      (encodeFormula (Code.imp (Code.allQ x (Code.imp v m)) (Code.imp v w))) := by
  let V' := encodeFormula v
  let M := abstractFree 0 x (encodeFormula m)
  let B := (^∀ M : V)
  let A := FinitePAProof.transposeAntecedent V' M
  let W := encodeFormula w
  have hvf := (encode_signed v).1
  have hvf' : IsSemiformula ℒₒᵣ 1 V' := ⟨hvf.isUFormula,hvf.bv_le.trans (zero_le _)⟩
  have hwf := (encode_signed w).1
  have hmf : IsSemiformula ℒₒᵣ 1 M := by simpa [M] using abstractFree_arity x (encode_signed m).1
  have hB : IsFormula ℒₒᵣ B := by simp [B,hmf]
  have hA : IsFormula ℒₒᵣ A := by simp [A,FinitePAProof.transposeAntecedent,hvf',hmf]
  have hfix := encodeFormula_closed_shift hv
  have hneg : shift ℒₒᵣ (neg ℒₒᵣ V') = neg ℒₒᵣ V' := by rw [shift_neg hvf,hfix]
  rw [encodePremises_append hk,encode_oldImp,encode_oldAll] at hd
  rw [encode_oldImp,encode_oldAllImp hv,encode_oldImp]
  have hdt := FinitePAProof.exactDeductionCode_ok (encodePremises_exact K).1 hvf hneg
    (show IsFormula ℒₒᵣ (neg ℒₒᵣ B ^⋎ W) by simp [hB,W,hwf]) hd
  have ht := FinitePAProof.transposeProofCode_ok (encodePremises K) hvf hfix hmf
  exact FinitePAProof.terminalTransposeCode_ok hA hvf hB hwf hdt ht

theorem terminal_named_base_transform {K v m w : V} (hk : Seq K) (hv : Code.Sent v) :
    FinitePAProof.Provable (encodePremises (K ⁀' v))
      (encodeFormula (Code.imp (Code.allQ 0 m) w)) →
    FinitePAProof.Provable (encodePremises K)
      (encodeFormula (Code.imp (Code.allQ 0 (Code.imp v m)) (Code.imp v w))) := by
  rintro ⟨d,hd⟩
  exact ⟨_,successorTerminalCode_ok hk hv 0 hd⟩

open private listed_append appended_axiom from PropSnd.NumeralRule.SingleDeductionExactPR

def successorTerminalReverseCode (x v m w d : V) : V :=
  FinitePAProof.terminalDetachCode (encodeFormula (Code.allQ x m)) (encodeFormula v) (encodeFormula w)
    d (axm {encodeFormula v} (encodeFormula v))

theorem successorTerminalReverseCode_ok {K v m w d : V} (hk : Seq K) (x : V)
    (hd : FinitePAProof.Proof (encodePremises K) d
      (encodeFormula (Code.imp (Code.allQ x m) (Code.imp v w)))) :
    FinitePAProof.Proof (encodePremises (K ⁀' v)) (successorTerminalReverseCode x v m w d)
      (encodeFormula (Code.imp (Code.allQ x m) w)) := by
  rw [encode_oldImp,encode_oldImp] at hd
  rw [encodePremises_append hk,encode_oldImp]
  let J := encodePremises K
  have hJ := (encodePremises_exact K).1
  have hv := (encode_signed v).1
  have h0 := appended_axiom (K:=J) hJ hv
  exact FinitePAProof.terminalDetachCode_ok (encode_signed (Code.allQ x m)).1 hv (encode_signed w).1
    ⟨hd.1,FinitePAProof.derivation_extend (fun _ => listed_append hJ) hd.2⟩ h0

theorem terminal_named_base_reverse {K v m w : V} (hk : Seq K) :
    FinitePAProof.Provable (encodePremises K)
      (encodeFormula (Code.imp (Code.allQ 0 m) (Code.imp v w))) →
    FinitePAProof.Provable (encodePremises (K ⁀' v))
      (encodeFormula (Code.imp (Code.allQ 0 m) w)) := by
  rintro ⟨d,hd⟩
  exact ⟨_,successorTerminalReverseCode_ok hk 0 hd⟩

end
end PropSnd.NumeralRule.NamedEncode
