import PropSnd.NumeralRule.NativeInheritedStatePR
import PropSnd.NumeralRule.NativeAtomicTransportPR
import PropSnd.NumeralRule.NativeSealTransportPR
import PropSnd.NumeralRule.NativeStepTerminalCompose

namespace PropSnd.NumeralRule.NativeInheritedArithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeOpen FinitePAProof NativeFixedNormalize
  NativeAtomicTransportPR NativeEqualityTransportFoldPR PositiveHistory
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private abbrev FP (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (i : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ i
private abbrev TP (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] :=
  Bootstrapping.Term V ℒₒᵣ
open private impUse from PropSnd.NumeralRule.NativeStepTerminalCompose

private def argAt : Nat → Program
  | 0 => .arg
  | n+1 => .snd (argAt n)

private def node (s : Program) (n : ℕ) (e : Program) : Program :=
  .plus (.pair s (.pair (.constant n) e)) .one

/-- Input ⟪p,u, G,A, A[p], A[u]⟫. No PA proof is supplied.
The arithmetic specialization and equality derivation are both run on the inputs. -/
def inheritedPointP : Program :=
  let p := .fst (argAt 0)
  let u := .fst (argAt 1)
  let g := .fst (argAt 2)
  let A := .fst (argAt 3)
  let a := .fst (argAt 4)
  let b := argAt 5
  let eq := NativeTermEqualityLeafPR.rawEqP p u
  let ng := .call nativeNegProgram g
  let na := .call nativeNegProgram a
  let ne := .call nativeNegProgram eq
  let S := .ins ng (.ins na (.ins b .zero))
  let L := .ins eq S
  let R := .ins ne S
  let ds := .fst (.call inheritedRangeStateP (.pair u p))
  let dt := .call fullEqualityTransportP (.pair A (.pair p u))
  let d := node S 8 (.pair eq (.pair (impUse L g eq ds) (node R 6 dt)))
  .call sealTransportP (.pair g (.pair a (.pair b d)))

theorem inheritedPointP_primrec : Primrec (Native.run inheritedPointP) :=
  Native.run_primrec _

attribute [local irreducible] inheritedRangeStateP fullEqualityTransportP sealTransportP
  nativeNegProgram in
theorem inheritedPointP_checked (p u : TP V) (A : FP V 1) :
    let G : FP V 0 := openSentGuard p ⋏
      ((⌜normalFormula Internal.inRange⌝ : FP V 2).subst ![p,u])
    let a := A.subst ![p]
    let b := A.subst ![u]
    PA.Proof (inheritedPointP.eval ⟪p.val,u.val,G.val,A.val,a.val,b.val⟫)
      ((a ➝ G ➝ b) : FP V 0).val := by
  intro G a b
  let E : FP V 0 := p ≐ u
  let S : V := insert (neg ℒₒᵣ G.val) (insert (neg ℒₒᵣ a.val) ({b.val}:V))
  let L : V := insert E.val S
  let R : V := insert (neg ℒₒᵣ E.val) S
  let st := inheritedRangeStateP.eval ⟪u.val,p.val⟫
  have hst := inheritedRangeStateP_checked p u
  change π₂ st = (G ➝ E).val ∧ Proof 0 (π₁ st) (π₂ st) at hst
  have hq : Proof 0 (π₁ st) (neg ℒₒᵣ G.val ^⋎ E.val) := by
    change Proof 0 (π₁ st) (G ➝ E).val
    exact hst.1 ▸ hst.2
  let P₁ := (impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))
    (.snd (.snd (.snd .arg))))
  let l := P₁.eval ⟪L,G.val,E.val,π₁ st⟫
  have hG := G.isSemiformula_zero
  have ha := a.isSemiformula_zero
  have hb := b.isSemiformula_zero
  have hE := E.isSemiformula_zero
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hG,ha,hb]
  have hl := impUse_ok (s:=L) (by simp [L,hE,hS]) hG hE
    (by simp [L,S]) (by simp [L]) hq
  let e := fullEqualityTransportP.eval ⟪A.val,p.val,u.val⟫
  have he : PA.DerivationOf e (transportContext (neg ℒₒᵣ E.val) a.val b.val) :=
    fullEqualityTransportP_checked A.isSemiformula_one p.isSemiterm u.isSemiterm
  have hsub : fstIdx e ⊆ R := by
    rw [he.1]
    intro x hx
    simp [transportContext,R,S] at hx ⊢
    tauto
  let r := wkRule R e
  have hr : PA.DerivationOf r R := ⟨by simp [r],
    Theory.Derivation.wkRule (by simp [R,hE,hS]) hsub ⟨rfl,he.2⟩⟩
  let d := cutRule S E.val l r
  have hd : PA.DerivationOf d S := ⟨by simp [d],
    Theory.Derivation.cutRule ⟨hl.1,(derivation_empty _).mp hl.2⟩ hr⟩
  have H := sealTransportP_checked hG ha hb hd.1 ((derivation_empty _).mpr hd.2)
  have eqG : nativeNegProgram.eval G.val = neg ℒₒᵣ G.val := nativeNegCode_exact hG.isUFormula
  have eqA : nativeNegProgram.eval a.val = neg ℒₒᵣ a.val := nativeNegCode_exact ha.isUFormula
  have eqE : nativeNegProgram.eval (qqEQ p.val u.val) = neg ℒₒᵣ (qqEQ p.val u.val) :=
    nativeNegCode_exact hE.isUFormula
  change PA.Proof _ (qqOr (neg ℒₒᵣ a.val) (qqOr (neg ℒₒᵣ G.val) b.val))
  have ed : inheritedPointP.eval ⟪p.val,u.val,G.val,A.val,a.val,b.val⟫ =
      sealTransportP.eval ⟪G.val,a.val,b.val,d⟫ := by
    simp [inheritedPointP,argAt,node,Program.eval_call,Program.eval_pair,Program.eval_arg,
      Program.eval_fst,Program.eval_snd,eqG,eqA,eqE,E,S,L,R,d,l,P₁,r,e,st,
      NativeTermEqualityLeafPR.rawEqP_exact,impUse,cutRule,wkRule,←emptyset_def]
  rw [ed]
  exact (proof_empty _ _).mp H

end
end PropSnd.NumeralRule.NativeInheritedArithmetic
