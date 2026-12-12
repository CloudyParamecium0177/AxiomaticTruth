import PropSnd.NumeralRule.NativeLobD2Instance
import PropSnd.NumeralRule.NativeLobD3Instance
import PropSnd.NumeralRule.NativeLobDiagonalProof
import PropSnd.NumeralRule.FreeGenerator
import Foundation.Meta.ClProver

/-! Literal rank-zero Löb proof in the actual native checker. No
primitive-recursive proof serializer is asserted here. -/
namespace PropSnd.NumeralRule.NativeLobRankZero
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode
open NativeFixedNormalize NativeLobFixedInstances NativeLobD2Instance NativeLobD3Instance
open NativeLobDiagonalSyntax NativeLobDiagonalProof NativeLobBaseIntrospection
open scoped LO.FirstOrder.Arithmetic
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 90000

private def F (p : V) : Bootstrapping.Formula V ℒₒᵣ :=
  ⟨encodeFormula p,(encode_signed p).1⟩
private abbrev pcode (K p : V) : V := Internal.atCode namedProvability 0 K p

private theorem F_query (K p : V) : F (pcode K p) = N0 K p := by
  apply Bootstrapping.Semiformula.ext
  exact (N0_val K p).symm

private theorem F_neg (p : V) : F (Code.neg p) = ∼(F p) := by
  apply Bootstrapping.Semiformula.ext
  change encodeFormula (Code.neg p) = neg ℒₒᵣ (encodeFormula p)
  rw [←(encode_signed p).2.2]
  simp [encodeFormula,formulaPair_neg]

private theorem F_imp (p q : V) : F (imp p q) = F p ➝ F q := by
  apply Bootstrapping.Semiformula.ext
  change encodeFormula (imp p q) = neg ℒₒᵣ (encodeFormula p) ^⋎ encodeFormula q
  rw [encode_imp,(encode_signed p).2.2]

open private encode_and from PropSnd.NumeralRule.NativeFixedFormulaQuote in
private theorem F_iff (p q : V) : F (iffCode p q) = F p ⭤ F q := by
  apply Bootstrapping.Semiformula.ext
  change encodeFormula (Code.and (imp p q) (imp q p)) = iff ℒₒᵣ (encodeFormula p) (encodeFormula q)
  rw [encode_and,encode_imp,encode_imp,(encode_signed p).2.2,(encode_signed q).2.2]
  rfl

private theorem necessitate (K w : V) (hw : Sent w)
    (h : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ F w) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ N0 K w := by
  have hp := (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp h
  obtain ⟨d,hd⟩ := hp
  have hs : (V ⊧/![K,w] (stage namedProvability 0)) :=
    (eval_stage namedProvability 0 K w).mpr
      ⟨hw,(namedProvability_exact _).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩⟩
  apply (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mpr
  rw [N0_val]
  exact rankZero_introspection_proof K w hs

private theorem diagLeft {l x b : Bootstrapping.Formula V ℒₒᵣ}
    (h : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ l ⭤ ∼x) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ l ➝ x ➝ b := by
  classical
  cl_prover [h]

private theorem distributedMP {x y a r : Bootstrapping.Formula V ℒₒᵣ}
    (hr : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ x ➝ r)
    (ha : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ x ➝ a)
    (h : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ r ➝ a ➝ y) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ x ➝ y := by
  classical
  cl_prover [hr,ha,h]

private theorem diagRight {l x y b : Bootstrapping.Formula V ℒₒᵣ}
    (hl : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ l ⭤ ∼x)
    (hxy : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ x ➝ y)
    (hb : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ ∼b) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (y ➝ b) ➝ l := by
  classical
  cl_prover [hl,hxy,hb]

theorem lobZero_typed (K b : V) (hb : Sent b)
    (hneg : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ ∼F b) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      N0 K (imp (pcode K b) b) ➝ N0 K b := by
  classical
  let T := (𝗣𝗔 : ArithmeticTheory).internalize V
  let l := diagSentence namedProvability 0 K
  let X := N0 K l
  let Y := N0 K b
  let r := imp (pcode K l) b
  let s := imp (pcode K b) b
  have hl : Sent l := sent_diagSentence namedProvability 0 K
  have hr : Sent r := sentImp _ _ (Internal.sent_atCode _ _ _ _) hb
  have hs : Sent s := sentImp _ _ (Internal.sent_atCode _ _ _ _) hb
  have hL : T ⊢ F l ⭤ ∼X := by
    have h := (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)
      (σ:=F (iffCode l (Code.neg (pcode K l))))).mpr
      (diagonal_internal namedProvability 0 K)
    rw [F_iff l (Code.neg (pcode K l)),F_neg (pcode K l),F_query K l] at h
    exact h
  have hKr : T ⊢ F (imp l r) := by
    rw [F_imp]
    change T ⊢ F l ➝ F (imp (pcode K l) b)
    rw [F_imp (pcode K l) b,F_query K l]
    change T ⊢ F l ➝ X ➝ F b
    exact diagLeft hL
  have hNR : T ⊢ N0 K (imp l r) := necessitate K _ (sentImp _ _ hl hr) hKr
  have hR : T ⊢ X ➝ N0 K r := literalD2 K l r hr ⨀! hNR
  have h3 : T ⊢ X ➝ N0 K (pcode K l) := literalD3Instance K l
  have h2 : T ⊢ N0 K r ➝ N0 K (pcode K l) ➝ Y := literalD2 K (pcode K l) b hb
  have hXY : T ⊢ X ➝ Y := distributedMP hR h3 h2
  have hS : T ⊢ F (imp s l) := by
    rw [F_imp]
    change T ⊢ F (imp (pcode K b) b) ➝ F l
    rw [F_imp (pcode K b) b,F_query K b]
    change T ⊢ (Y ➝ F b) ➝ F l
    exact diagRight hL hXY hneg
  have hNS : T ⊢ N0 K (imp s l) := necessitate K _ (sentImp _ _ hs hl) hS
  have hSX : T ⊢ N0 K s ➝ X := literalD2 K s l hl ⨀! hNS
  change T ⊢ N0 K s ➝ Y
  exact C!_trans hSX hXY

private def bot : V := Code.neg (Code.eqn 0 0)

open private encode_eqn from PropSnd.NumeralRule.NativeFixedFormulaQuote in
private theorem bot_false : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ ∼F (bot (V:=V)) := by
  classical
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  rw [bot,F_neg]
  have he : F (Code.eqn (0:V) 0) = ((𝕹 (0:V)) ≐ (𝕹 (0:V))) := by
    apply Bootstrapping.Semiformula.ext
    change encodeFormula (Code.eqn (0:V) 0) = qqEQ (numeral (0:V)) (numeral (0:V))
    simp [encode_eqn,nativeZero_eq]
  rw [he]
  exact dni! ⨀! Bootstrapping.Arithmetic.eq_refl (𝗣𝗔 : ArithmeticTheory) (𝕹 (0:V))

theorem lobZero_native (K : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula
      (imp (pcode K (imp (pcode K bot) bot)) (pcode K bot))) := by
  have hb : Sent (bot (V:=V)) := by
    unfold bot
    exact sentNeg _ sentZeroEq
  have hl := lobZero_typed K (bot (V:=V)) hb bot_false
  have e := (F_imp (pcode K (imp (pcode K bot) bot)) (pcode K bot)).trans
    (congrArg₂ (fun x y : Bootstrapping.Formula V ℒₒᵣ => x ➝ y)
      (F_query K (imp (pcode K bot) bot)) (F_query K bot))
  have hf : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      F (imp (pcode K (imp (pcode K bot) bot)) (pcode K bot)) := e.symm ▸ hl
  exact (tprovable_iff_provable (V:=V) (L:=ℒₒᵣ) (T:=𝗣𝗔)).mp hf

theorem lobZero_paper (K : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula
      (imp (FreeGenerator.atCode namedProvability 0 K
        (imp (FreeGenerator.atCode namedProvability 0 K (Code.neg (Code.eqn 0 0)))
          (Code.neg (Code.eqn 0 0))))
        (FreeGenerator.atCode namedProvability 0 K (Code.neg (Code.eqn 0 0))))) := by
  simpa only [FreeGenerator.atCode_eq,bot] using lobZero_native K

end
end PropSnd.NumeralRule.NativeLobRankZero
