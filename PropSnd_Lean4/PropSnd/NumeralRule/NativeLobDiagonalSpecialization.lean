import PropSnd.NumeralRule.NativeLobDiagonalGraph

namespace PropSnd.NumeralRule.NativeLobDiagonalSpecialization
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode NativeFixedNormalize
open NativeLobDiagonalSyntax NativeLobDiagonalGraph
open scoped LO.FirstOrder.Arithmetic

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

noncomputable def normalizedGuard (p : V) : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
  (⌜normalFormula diagGuard⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst
    ![Bootstrapping.Semiterm.bvar 0,(SNum p).bShift]

private theorem quoteSubst (p : Semisentence ℒₒᵣ n) (ts : Fin n → ClosedSemiterm ℒₒᵣ m) :
    (⌜p ⇜ ts⌝ : Bootstrapping.Semiformula V ℒₒᵣ m) =
      (⌜p⌝ : Bootstrapping.Semiformula V ℒₒᵣ n).subst (fun j => ⌜ts j⌝) := by
  simp only [FirstOrder.Sentence.typed_quote_def,FirstOrder.Semiformula.coe_subst_eq_subst_coe,
    FirstOrder.Semiformula.typed_quote_substs]
  rfl

private theorem specializeFunctionality (φ : Semisentence ℒₒᵣ 2)
    (h : (𝗣𝗔 : ArithmeticTheory) ⊢ “∀ d p, !φ d p → ∀ y, !φ y p ↔ d = y”)
    (d p : Bootstrapping.Term V ℒₒᵣ) :
    let N : Bootstrapping.Semiformula V ℒₒᵣ 2 := ⌜φ⌝
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (N.subst ![d,p]) ➝ ∀'
        ((N.subst ![Bootstrapping.Semiterm.bvar 0,p.bShift]) ⭤
          (d.bShift ≐ Bootstrapping.Semiterm.bvar 0)) := by
  let F : Semisentence ℒₒᵣ 2 := “p d. !φ d p → ∀ y, !φ y p ↔ d = y”
  have hex : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' F := h
  have hf : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      (⌜∀' ∀' F⌝ : Bootstrapping.Semiformula V ℒₒᵣ 0) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜hex.get⌝,proof_of_quote_proof _⟩
  have hf' : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ ∀' ∀'
      (⌜F⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2) := by simpa using hf
  simpa [F, quoteSubst, FirstOrder.Semiterm.empty_typed_quote_bvar, Bootstrapping.Semiformula.substs_substs, Bootstrapping.SemitermVec.q,Matrix.comp_vecCons',Matrix.vecHead,Matrix.vecTail,Fin.succ] using TProof.specialize₂! hf' p d

private theorem qfVal (φ : Semisentence ℒₒᵣ 2) (K w : V) :
    encodeFormula (qf 3 ![num K,num w] φ) =
      ((⌜normalFormula φ⌝ : Bootstrapping.Semiformula V ℒₒᵣ 2).subst ![SNum K,SNum w]).val := by
  have e := encode_qf_successor 3 ![K,w] φ
  have ev : (fun i => num (![K,w] i)) = ![num K,num w] := by
    funext i
    fin_cases i <;> rfl
  rw [ev] at e
  have uv : (fun i => SNum (![K,w] i)) = ![SNum K,SNum w] := by
    funext i
    fin_cases i <;> rfl
  simpa only [SNum,←uv] using e

set_option maxHeartbeats 1100000 in
theorem diagGuard_functional_instance (p d : V) (h : d = replace 2 (num p) p) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ∀' (normalizedGuard p ⭤ ((SNum d).bShift ≐ Bootstrapping.Semiterm.bvar 0)) := by
  let N : Bootstrapping.Semiformula V ℒₒᵣ 2 := ⌜normalFormula diagGuard⌝
  have de := qfVal diagGuard d p
  have hd : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ N.subst ![SNum d,SNum p] :=
    (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mpr (de ▸ diagGuard_native p d h)
  exact specializeFunctionality (normalFormula diagGuard) diagGuard_normalized_functional
    (SNum d) (SNum p) ⨀! hd

end PropSnd.NumeralRule.NativeLobDiagonalSpecialization
