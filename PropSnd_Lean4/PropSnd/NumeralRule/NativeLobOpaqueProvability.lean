import PropSnd.NumeralRule.NativeLobOpaqueCoupling
import PropSnd.NumeralRule.NativeLobFixedInstances

namespace PropSnd.NumeralRule.NativeLobOpaqueDiagonal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode PropSnd.Definability
open NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500

open private opaqueGraphSigma from PropSnd.NumeralRule.NativeLobOpaqueDiagonal

private theorem graphInstance (y g b : V) (h : y = opaqueWrap g b) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
       (⌜normalFormula opaqueGraph⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst
         ![SNum y,SNum g,SNum b] := by
  apply NativeLobFixedInstances.sigmaIII
  · change Hierarchy 𝚺 1 opaqueGraphSigma.val
    cases opaqueGraphSigma with | mkSigma _ h => exact h
  · exact (opaqueGraph_exact y g b).mpr h

private theorem slots (d g b : V) :
    graphSwapped.subst ![(SNum b),(SNum g),(SNum d)] =
      (⌜normalFormula opaqueGraph⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst
        ![SNum d,SNum g,SNum b] := by
  unfold graphSwapped
  rw [Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  congr 1
  funext j
  fin_cases j <;> simp

private def numShift (a : V) : (n : Nat) → Bootstrapping.Semiterm V ℒₒᵣ n
  | 0 => SNum a
  | n+1 => (numShift a n).bShift

private theorem numShift_val (a : V) (n : Nat) : (numShift a n).val = successorNumeral a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change termBShift ℒₒᵣ (numShift a n).val = _
    rw [ih,successorNumeral_termBShift]

private theorem numClosedSub (a : V) {n : Nat} (w : Bootstrapping.SemitermVec V ℒₒᵣ 0 n) :
    (SNum a).subst w = numShift a n := by
  apply Bootstrapping.Semiterm.ext
  rw [numShift_val]
  exact successorNumeral_termSubst a w.isSemitermVec

theorem literal_guard_hit (d g b : V) (h : d = opaqueWrap g b) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (literalGuardF g b).subst ![SNum d] := by
  let T := (𝗣𝗔 : ArithmeticTheory).internalize V
  let B : Bootstrapping.Semiformula V ℒₒᵣ 2 :=
    ((Bootstrapping.Semiterm.bvar 0) ≐ (SNum b).bShift.bShift) ⋏
      graphSwapped.subst ![Bootstrapping.Semiterm.bvar 0,Bootstrapping.Semiterm.bvar 1,(SNum d).bShift.bShift]
  let C : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
    ((Bootstrapping.Semiterm.bvar 0) ≐ (SNum b).bShift) ⋏
      graphSwapped.subst ![Bootstrapping.Semiterm.bvar 0,(SNum g).bShift,(SNum d).bShift]
  have hg := graphInstance d g b h
  have hbb : T ⊢ SNum b ≐ SNum b := by
    letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
    exact Bootstrapping.Arithmetic.eq_refl (𝗣𝗔 : ArithmeticTheory) _
  have hgg : T ⊢ SNum g ≐ SNum g := by
    letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
    exact Bootstrapping.Arithmetic.eq_refl (𝗣𝗔 : ArithmeticTheory) _
  have hC : T ⊢ C.subst ![SNum b] := by
    simpa [C,Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ),slots] using K!_intro hbb hg
  have hE : T ⊢ ∃' C := by
    exact ⟨TProof.exIntro C (SNum b) hC.get⟩
  let D : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
    ((Bootstrapping.Semiterm.bvar 0) ≐ (SNum g).bShift) ⋏ (∃' B)
  have hD : T ⊢ D.subst ![SNum g] := by
    simpa [D,B,C,Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ),Bootstrapping.SemitermVec.q, Bootstrapping.Semiterm.bShift_substs_succ, Matrix.vecTail, Matrix.vecHead, Function.comp_def, numClosedSub, numShift] using K!_intro hgg hE
  have hED : T ⊢ ∃' D := ⟨TProof.exIntro D (SNum g) hD.get⟩
  simpa [literalGuardF,D,B,Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ),Bootstrapping.SemitermVec.q,
    Bootstrapping.Semiterm.bShift_substs_succ, Matrix.vecTail, Matrix.vecHead, Function.comp_def, numClosedSub, numShift] using hED

def guardExternal : Semisentence ℒₒᵣ 3 :=
  “d g b. ∃ u, u=g ∧ ∃ v, v=b ∧ !(normalFormula opaqueGraph) d u v”

def functionExternal : Semisentence ℒₒᵣ 3 :=
  “d g b. !guardExternal d g b → ∀ y, !guardExternal y g b ↔ d=y”

attribute [local irreducible] opaqueGraph

private theorem guardExternal_eval {M : Type} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔] (d g b : M) :
    Semiformula.Evalbm M ![d,g,b] guardExternal ↔ d = opaqueWrap g b := by
  have h (d g b u v : M) :
      (fun i => FirstOrder.Semiterm.val (standardModel M) ![v,u,d,g,b] Empty.elim
        (![ #2, #1, #0 ] i)) = ![d,u,v] := by
    funext i
    fin_cases i <;> simp
  simp [guardExternal,h,normalFormula_eval,opaqueGraph_exact]

theorem pa_guard_function : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' functionExternal) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,functionExternal]
  intro b g d h y
  have e₁ : (fun i => FirstOrder.Semiterm.val (standardModel M) ![d,g,b] Empty.elim
      (![ #0, #1, #2 ] i)) = ![d,g,b] := by
    funext i
    fin_cases i <;> simp
  have e₂ : (fun i => FirstOrder.Semiterm.val (standardModel M) ![y,d,g,b] Empty.elim
      (![ #0, #2, #3 ] i)) = ![y,g,b] := by
    funext i
    fin_cases i <;> simp
  rw [e₁] at h
  rw [e₂]
  exact (guardExternal_eval y g b).trans (by rw [(guardExternal_eval d g b).mp h]; exact eq_comm)

open private quoteSubst from PropSnd.NumeralRule.NativeLobDiagonalSpecialization
open private openCode from PropSnd.NumeralRule.NativeLobDiagonalProof
open private encode_imp_eq from PropSnd.NumeralRule.NativeLobDiagonalProof
open private encode_and from PropSnd.NumeralRule.NativeFixedFormulaQuote

private theorem guardExternal_subst {n : Nat} (y : Bootstrapping.Semiterm V ℒₒᵣ n) (g b : V) :
    (⌜guardExternal⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst
      ![y,numShift g n,numShift b n] = (literalGuardF g b).subst ![y] := by
  simp only [guardExternal,literalGuardF,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,
    Bootstrapping.Semiformula.substs_ex,Bootstrapping.Semiformula.substs_and,
    quoteSubst,substs_equals,
    Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  simp [graphSwapped,Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ),
    Bootstrapping.SemitermVec.q, Bootstrapping.Semiterm.bShift_substs_succ,
    Matrix.vecTail,Matrix.vecHead,Function.comp_def,numClosedSub,numShift]

theorem literal_guard_functional (d g b : V) (h : d = opaqueWrap g b) :
    (𝗣𝗔 : ArithmeticTheory).internalize V ⊢
      ∀' (literalGuardF g b ⭤ ((SNum d).bShift ≐ Bootstrapping.Semiterm.bvar 0)) := by
  let T := (𝗣𝗔 : ArithmeticTheory).internalize V
  have hf : T ⊢ (⌜∀' ∀' ∀' functionExternal⌝ : Bootstrapping.Formula V ℒₒᵣ) :=
    (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
      ⟨⌜pa_guard_function.get⌝,proof_of_quote_proof _⟩
  have hf' : T ⊢ ∀' ∀' ∀' (⌜functionExternal⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3) := by
    simpa using hf
  have hs : T ⊢ (literalGuardF g b).subst ![SNum d] ➝
      ∀' (literalGuardF g b ⭤ ((SNum d).bShift ≐ Bootstrapping.Semiterm.bvar 0)) := by
    have e0 : (⌜guardExternal⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst
        ![SNum d,SNum g,SNum b] = (literalGuardF g b).subst ![SNum d] :=
      guardExternal_subst (SNum d) g b
    have e1 : (⌜guardExternal⌝ : Bootstrapping.Semiformula V ℒₒᵣ 3).subst
        ![Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) (0:Fin 1),(SNum g).bShift,(SNum b).bShift] = literalGuardF g b := by
      have e := guardExternal_subst (Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) (0:Fin 1)) g b
      rw [Bootstrapping.Semiformula.subst_eq_self₁ (L:=ℒₒᵣ)] at e
      exact e
    have H := TProof.specialize₃! hf' (SNum d) (SNum g) (SNum b)
    simp [functionExternal,quoteSubst,FirstOrder.Semiterm.empty_typed_quote_bvar,
      Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ),Bootstrapping.SemitermVec.q,
      Matrix.vecHead,Matrix.vecTail,Function.comp_def] at H
    rw [e0,e1] at H
    exact H
  exact hs ⨀! literal_guard_hit d g b h

/-- Exact opaque fixed point in the native proof predicate, not yet a PR
producer for that proof. The internal rank and the parameter K are arbitrary. -/
theorem opaque_diagonal_internal (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula
      (iffCode (opaqueDiag base i K) (Code.neg (Internal.atCode base i K (opaqueDiag base i K))))) := by
  let g : V := opaqueGuardCode
  let b := Internal.template base i K
  let d := opaqueDiag base i K
  let G := literalGuardF g b
  let A := openCode (Code.neg b)
  have ht : (SNum d).shift = SNum d := by
    apply Bootstrapping.Semiterm.ext
    simp [SNum]
  have hb : d = opaqueWrap g b := rfl
  have hF := NativeLobDiagonalCollapse.collapse G A (SNum d) ht
    (literal_guard_hit d g b hb) (literal_guard_functional d g b hb)
  have hp := (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mp hF
  change (𝗣𝗔 : ArithmeticTheory).Provable
    (Bootstrapping.iff ℒₒᵣ (∀' (G ➝ A) : Bootstrapping.Formula V ℒₒᵣ).val
      (A.subst ![SNum d]).val) at hp
  have e₁ : (∀' (G ➝ A) : Bootstrapping.Formula V ℒₒᵣ).val = encodeFormula d :=
    opaqueDiag_native_exact base i K
  have e₂ : (A.subst ![SNum d]).val = encodeFormula (Code.neg (Internal.atCode base i K d)) :=
    opaquePayload_native_exact base i K d
  rw [e₁,e₂] at hp
  change (𝗣𝗔 : ArithmeticTheory).Provable (encodeFormula (Code.and
    (imp d (Code.neg (Internal.atCode base i K d))) (imp (Code.neg (Internal.atCode base i K d)) d)))
  rw [encode_and,encode_imp_eq,encode_imp_eq]
  exact hp

end
end PropSnd.NumeralRule.NativeLobOpaqueDiagonal
