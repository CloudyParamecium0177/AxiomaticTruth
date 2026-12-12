import PropSnd.NumeralRule.WitnessVectorJointLogic
import PropSnd.NumeralRule.NativeAbstractionClosed

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1300000

open private SeqProof seqEM seqAnd seqOr seqAll seqEx seqWk seqCut from PropSnd.NumeralRule.NativeQuantifierTranspose

theorem native_exists_terminal {K m w : V} (hm : IsSemiformula ℒₒᵣ 1 m)
    (hw : IsFormula ℒₒᵣ w) (hs : shift ℒₒᵣ w = w)
    (hE : FinitePAProof.Provable K (^∃ m)) :
    FinitePAProof.Provable K (neg ℒₒᵣ (^∀ (neg ℒₒᵣ m ^⋎ w)) ^⋎ w) := by
  let B : V := m ^⋏ neg ℒₒᵣ w
  let A : V := ^∀ (neg ℒₒᵣ m ^⋎ w)
  let E : V := ^∃ m
  let q : V := neg ℒₒᵣ m
  let n : V := neg ℒₒᵣ A
  let Z : V := n ^⋎ w
  let S : V := {Z}
  let R := insert (neg ℒₒᵣ E) S
  let H := insert n (insert w R)
  let f := free ℒₒᵣ m
  let g := free ℒₒᵣ q
  let P := insert g (setShift ℒₒᵣ H)
  let D := insert (f ^⋏ neg ℒₒᵣ w) P
  have hq : IsSemiformula ℒₒᵣ 1 q := hm.neg
  have hw₁ : IsSemiformula ℒₒᵣ 1 w := ⟨hw.isUFormula, hw.bv_le.trans (zero_le _)⟩
  have hA : IsFormula ℒₒᵣ A := by simp [A,hm,hw₁]
  have hB : IsSemiformula ℒₒᵣ 1 B := by simp [B,hm,hw₁]
  have hE' : IsFormula ℒₒᵣ E := by simp [E,hm]
  have hn : IsFormula ℒₒᵣ n := hA.neg
  have hZ : IsFormula ℒₒᵣ Z := by simp [Z,hn,hw]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hZ]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,hE'.neg,hS]
  have hH : IsFormulaSet ℒₒᵣ H := by simp [H,hn,hw,hR]
  have hf : IsFormula ℒₒᵣ f := hm.free
  have hg : IsFormula ℒₒᵣ g := hq.free
  have hP : IsFormulaSet ℒₒᵣ P := by simp [P,hg,hH]
  have hD : IsFormulaSet ℒₒᵣ D := by simp [D,hf,hw.neg,hP]
  have hN : n = ^∃ B := by
    unfold n A B
    rw [neg_all (by simp [hm.isUFormula,hw.isUFormula] : IsUFormula ℒₒᵣ (neg ℒₒᵣ m ^⋎ w)),
      neg_or hm.isUFormula.neg hw.isUFormula, hm.isUFormula.neg_neg]
  have hAll : (^∀ q) ∈ H := by
    have he : neg ℒₒᵣ E = ^∀ q := by simp [E,q,hm.isUFormula]
    rw [←he]
    simp [H,R]
  have hWP : w ∈ P := by
    have hM : shift ℒₒᵣ w∈setShift ℒₒᵣ H :=
      (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨w,by simp [H],rfl⟩
    rw [hs] at hM
    simp [P,hM]
  have hBP : (^∃ (shift ℒₒᵣ B)) ∈ P := by
    have hM : shift ℒₒᵣ n∈setShift ℒₒᵣ H :=
      (mem_setShift_iff (L:=ℒₒᵣ)).mpr ⟨n,by simp [H],rfl⟩
    rw [hN,shift_ex hB.isUFormula] at hM
    simp [P,hM]
  have hg' : g = neg ℒₒᵣ f := by
    unfold g q f
    rw [show free ℒₒᵣ (neg ℒₒᵣ m) = substs1 ℒₒᵣ (^&0) (shift ℒₒᵣ (neg ℒₒᵣ m)) from rfl,
      shift_neg hm]
    unfold substs1
    rw [substs_neg hm.shift (by simp : IsSemitermVec ℒₒᵣ (1:V) 0 (?[ (^&0 : V) ]))]
    rfl
  have hI : substs1 ℒₒᵣ (^&0) (shift ℒₒᵣ B) = f ^⋏ neg ℒₒᵣ w := by
    unfold B
    rw [shift_and hm.isUFormula hw.isUFormula.neg,shift_neg hw,hs]
    unfold substs1
    rw [substs_and hm.shift.isUFormula hw.isUFormula.neg]
    rw [show subst ℒₒᵣ (?[ (^&0 : V) ]) (neg ℒₒᵣ w) = neg ℒₒᵣ w from
      FinitePAProof.vacuous_substs1 hw.neg (by simp)]
    rfl
  have hL := seqEM (K:=K) (p:=f) (s:=insert f D) (by simp [hf,hD])
    (by simp) (by rw [←hg']; simp [D,P])
  have hR' := seqEM (K:=K) (p:=w) (s:=insert (neg ℒₒᵣ w) D) (by simp [hw,hD])
    (by simp [D,hWP]) (by simp)
  have hPair := seqAnd (K:=K) hD (show f ^⋏ neg ℒₒᵣ w ∈ D by simp [D]) hL hR'
  have hDst : insert (substs1 ℒₒᵣ (^&0) (shift ℒₒᵣ B)) P = D := by rw [hI]
  have hd := seqEx (t:= (^&0 : V)) hP hBP (by simp) (hDst.symm ▸ hPair)
  have hUn := seqAll (K:=K) hH hAll hd
  have hOr := seqOr (K:=K) hR (show n ^⋎ w ∈ R by simp [R,S,Z]) hUn
  obtain ⟨a,ha⟩ := hE
  have hLeft := seqWk (K:=K) (s:=({E}:V)) (S:=insert E S)
    (by simp [hE',hS]) (by
      intro x hx
      have he : x=E := by simpa using hx
      exact he.symm ▸ (by simp : E ∈ insert E S)) ha
  exact ⟨_,seqCut hS hLeft hOr⟩

theorem vector_exists_terminal {k W out : V} (hOut : Sent out) :
    VBase k (exQ 0 W) → VBase k (imp (allQ 0 (imp W out)) out) := by
  rw [vector_base_iff,vector_base_iff,encode_oldImp,encode_oldAll,encode_oldImp]
  let m := abstractFree 0 0 (encodeFormula W)
  let w := encodeFormula out
  have hm : IsSemiformula ℒₒᵣ 1 m := by
    simpa [m] using abstractFree_arity (0:V) (encode_signed W).1
  have hw : IsFormula ℒₒᵣ w := (encode_signed out).1
  have hW : IsFormula ℒₒᵣ (encodeFormula W) := (encode_signed W).1
  have hab : abstractFree 0 0 (neg ℒₒᵣ (encodeFormula W) ^⋎ w) =
      neg ℒₒᵣ m ^⋎ w := by
    rw [abstractFree_or _ _ hW.isUFormula.neg hw.isUFormula,
      abstractFree_neg 0 hW, abstractFree_encoded_closed hOut]
  rw [hab]
  have hNeg (q : V) : encodeFormula (Code.neg q) = neg ℒₒᵣ (encodeFormula q) := by
    rw [←(encode_signed q).2.2]
    simp [encodeFormula,encodeComplement,formulaPair_neg]
  have he : encodeFormula (exQ 0 W) = ^∃ m := by
    unfold exQ
    rw [hNeg,encode_oldAll,hNeg,abstractFree_neg 0 hW,neg_all hm.isUFormula.neg,
      hm.isUFormula.neg_neg]
  rw [he]
  exact native_exists_terminal hm hw (encodeFormula_closed_shift hOut)

end
end PropSnd.NumeralRule.WitnessVectorBase
