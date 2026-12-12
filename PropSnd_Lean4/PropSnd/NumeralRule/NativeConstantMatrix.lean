import PropSnd.NumeralRule.NamedFormulaProgram
import PropSnd.NumeralRule.NativeAbstractionClosed
import PropSnd.NumeralRule.NativeVacuousContext
import PropSnd.NumeralRule.FinitePAMonotone

namespace PropSnd.NumeralRule.NativeConstantMatrix
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic Program NamedEncode NativeAbstraction
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def logicalP : Program :=
  let p := Program.arg
  let n := Program.call FinitePAProof.nativeNegProgram p
  let ex := Program.plus (.pair (.constant 7) n) .one
  let o := Program.plus (.pair (.constant 5) (.pair ex p)) .one
  let s := Program.ins o .zero
  let u := Program.ins ex (.ins p s)
  let ax := Program.plus (.pair (.ins n u) (.pair .zero p)) .one
  let exD := Program.plus (.pair u (.pair (.constant 5) (.pair n (.pair (.call encodeTermProgram .zero) ax)))) .one
  .plus (.pair s (.pair (.constant 3) (.pair ex (.pair p exD)))) .one

theorem logicalP_exact {p : V} (hp : IsFormula ℒₒᵣ p) :
    (𝗣𝗔 : ArithmeticTheory).Proof (logicalP.eval p) (qqOr (qqEx (neg ℒₒᵣ p)) p) := by
  let n := neg ℒₒᵣ p
  let Z := qqEx n
  let O := qqOr Z p
  let s : V := insert O ∅
  let u : V := insert Z (insert p s)
  have hp1 : IsSemiformula ℒₒᵣ (1:V) p := ⟨hp.1,hp.2.trans (zero_le _)⟩
  have hs : IsFormulaSet ℒₒᵣ s := by simp [s,O,Z,n,hp,hp1]
  have hu : IsFormulaSet ℒₒᵣ u := by simp [u,Z,n,hp,hp1,hs]
  have hterm : IsTerm ℒₒᵣ (nativeZero : V) := by simp [nativeZero_eq]
  have hneg : IsFormula ℒₒᵣ n := hp.neg
  have hv := FinitePAProof.vacuous_substs1 hneg hterm
  have he : FinitePAProof.nativeNegProgram.eval p = n :=
    FinitePAProof.nativeNegCode_exact hp.isUFormula
  have hc : logicalP.eval p =
      orIntro s Z p (exIntro u n nativeZero (axL (insert n u) p)) := by
    have hz : encodeTermProgram.eval (∅:V) = nativeZero := encode_zero
    simp [logicalP,he,s,u,O,Z,n,qqOr,qqEx,hz,orIntro,exIntro,axL,←emptyset_def]
  rw [hc]
  have h₁ : (𝗣𝗔 : ArithmeticTheory).DerivationOf (axL (insert n u) p) (insert n u) :=
    ⟨by simp,Theory.Derivation.axL (by simp [hneg,hu]) (by simp [u])
        (by simp [n])⟩
  have h₂ : (𝗣𝗔 : ArithmeticTheory).DerivationOf
      (exIntro u n nativeZero (axL (insert n u) p)) u :=
    ⟨by simp,Theory.Derivation.exIntro (by simp [u,Z]) hterm (hv.symm ▸ h₁)⟩
  exact ⟨by simp [s,O,Z,n], Theory.Derivation.orIntro (by simp [s,O]) h₂⟩

def oldConstantP : Program := .call logicalP encodeFormulaP

theorem oldConstantP_code {p : V} (hp : Code.Sent p) :
    (𝗣𝗔 : ArithmeticTheory).Proof (oldConstantP.eval p)
      (encodeFormula (Code.imp (Code.allQ 0 p) p)) := by
  have h := logicalP_exact (encode_signed p).1
  rw [encode_terminal,(encode_signed p).2.2,abstractFree_encoded_closed_neg hp]
  simpa [oldConstantP,encodeFormulaP_exact] using h

theorem oldConstantP_primrec : Primrec (Native.run oldConstantP) := Native.run_primrec _

theorem named_constant_terminal {p : V} (K : V) (hp : Code.Sent p) :
    Semiformula.Evalbm V ![K,Code.imp (Code.allQ 0 p) p] namedProvability := by
  rw [namedProvability_exact]
  exact ⟨_, FinitePAProof.native_PA_proof_in_extension (oldConstantP_code hp)⟩

theorem truth_atCode_last_named {T : V → Prop} (cl : PropSnd.Hilbert.Clauses T)
    (n K p : V) (hp : Code.Sent p) :
    T (Internal.atCode namedProvability (n+1) K p) ↔ ∃ m, Code.Sent (Code.allQ 0 m) ∧
      (∀ x, T (Internal.atCode namedProvability n K (Code.replace 0 (Code.num x) m))) ∧
      Semiformula.Evalbm V ![K,Code.imp (Code.allQ 0 m) p] namedProvability :=
  Internal.truth_atCode_last cl _ n K p hp (named_constant_terminal K hp)

def terminalTargetP : Program :=
  .call encodeFormulaP (.imp (.allQ .zero .arg) .arg)

noncomputable def verifiesConstantMatrix : Sentence ℒₒᵣ :=
  “∀ p, !PropSnd.Arithmetic.sentenceDef p → ∃ d w,
    !oldConstantP.graph d p ∧ !terminalTargetP.graph w p ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d w”

theorem paVerifiesConstantMatrix : (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesConstantMatrix := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simpa [verifiesConstantMatrix,models_iff,(Program.impl _).spec.iff,terminalTargetP,encodeFormulaP_exact,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff]
    using fun (p : M) (h : Code.Sent p) => oldConstantP_code h

end
end PropSnd.NumeralRule.NativeConstantMatrix
