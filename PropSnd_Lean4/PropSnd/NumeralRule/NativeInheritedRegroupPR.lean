import PropSnd.NumeralRule.NativeSealTransportPR
import PropSnd.NumeralRule.NativeUnsealImpTwoPR

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic
open PropSnd.NumeralRule.NativeFreshTransport
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
set_option maxHeartbeats 1700000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)
private def node (s : Program) (n : ℕ) (e : Program) : Program :=
  .plus (.pair s (.pair (.constant n) e)) .one
private def bin (tag : ℕ) (x y : Program) : Program :=
  .plus (.pair (.constant tag) (.pair x y)) .one
private def np (x : Program) : Program := .call nativeNegProgram x

/-- Point cut for the constant-matrix range, with the two stationary
assumptions grouped before the eigenvariable is closed. -/
def inheritedRegroupP : Program :=
  let s := .fst .arg
  let r := .fst (.snd .arg)
  let a := .fst (.snd (.snd .arg))
  let b := .fst (.snd (.snd (.snd .arg)))
  let d := .snd (.snd (.snd (.snd .arg)))
  let U := bin 4 s r
  let H := bin 4 s a
  let base := .ins (np H) (.ins b .zero)
  let goal := .ins (np r) base
  let S := .ins (np s) (.ins (np a) goal)
  let L := .ins U S
  let R := .ins (np U) S
  let dl := node L 2 (.pair s (.pair r (.pair (node (.ins s L) 0 s) (node (.ins r L) 0 r))))
  let dr := node R 6 (.call unsealImpTwoP (.pair a (.pair U (.pair b d))))
  let dx := node S 8 (.pair U (.pair dl dr))
  let dy := node goal 3 (.pair (np s) (.pair (np a) dx))
  .call sealTransportP (.pair r (.pair H (.pair b dy)))

theorem inheritedRegroupP_primrec : Primrec (Native.run inheritedRegroupP) := Native.run_primrec _

attribute [local irreducible] unsealImpTwoP sealTransportP nativeNegProgram in
theorem inheritedRegroupP_eval {s r a b : V} (d : V)
    (hs : IsFormula ℒₒᵣ s) (hr : IsFormula ℒₒᵣ r)
    (ha : IsFormula ℒₒᵣ a) :
    let U := s ^⋏ r
    let H := s ^⋏ a
    let G : V := insert (neg ℒₒᵣ r) (insert (neg ℒₒᵣ H) ({b}:V))
    let S := insert (neg ℒₒᵣ s) (insert (neg ℒₒᵣ a) G)
    let L := insert U S
    let R := insert (neg ℒₒᵣ U) S
    let F₁ := axL (insert s L) s
    let F₂ := axL (insert r L) r
    let l := andIntro L s r F₁ F₂
    let r₀ := unsealImpTwoP.eval ⟪a,U,b,d⟫
    let rr := wkRule R r₀
    let x := cutRule S U l rr
    let y := orIntro G (neg ℒₒᵣ s) (neg ℒₒᵣ a) x
    inheritedRegroupP.eval ⟪s,r,a,b,d⟫ = sealTransportP.eval ⟪r,H,b,y⟫ := by
  intro U H G S L R F₁ F₂ l r₀ rr x y
  have hU : IsFormula ℒₒᵣ U := by simp [U,hs,hr]
  have hH : IsFormula ℒₒᵣ H := by simp [H,hs,ha]
  have ens : nativeNegProgram.eval s = neg ℒₒᵣ s := nativeNegCode_exact hs.isUFormula
  have enr : nativeNegProgram.eval r = neg ℒₒᵣ r := nativeNegCode_exact hr.isUFormula
  have ena : nativeNegProgram.eval a = neg ℒₒᵣ a := nativeNegCode_exact ha.isUFormula
  have enU : nativeNegProgram.eval (⟪4,⟪s,r⟫⟫+1) = neg ℒₒᵣ (⟪4,⟪s,r⟫⟫+1) := nativeNegCode_exact hU.isUFormula
  have enH : nativeNegProgram.eval (⟪4,⟪s,a⟫⟫+1) = neg ℒₒᵣ (⟪4,⟪s,a⟫⟫+1) := nativeNegCode_exact hH.isUFormula
  simp [inheritedRegroupP,node,bin,np,ens,enr,ena,enU,enH,U,H,G,S,L,R,F₁,F₂,
    l,r₀,rr,x,y,axL,andIntro,wkRule,cutRule,orIntro,qqAnd,←emptyset_def]

attribute [local irreducible] unsealImpTwoP sealTransportP nativeNegProgram in
theorem inheritedRegroupP_checked {s r a b d : V}
    (hs : IsFormula ℒₒᵣ s) (hr : IsFormula ℒₒᵣ r)
    (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b)
    (hd : Proof 0 d (neg ℒₒᵣ a ^⋎ (neg ℒₒᵣ (s ^⋏ r) ^⋎ b))) :
    Proof 0 (inheritedRegroupP.eval ⟪s,r,a,b,d⟫)
      (neg ℒₒᵣ (s ^⋏ a) ^⋎ (neg ℒₒᵣ r ^⋎ b)) := by
  let U := s ^⋏ r
  let H := s ^⋏ a
  let G : V := insert (neg ℒₒᵣ r) (insert (neg ℒₒᵣ H) ({b}:V))
  let S := insert (neg ℒₒᵣ s) (insert (neg ℒₒᵣ a) G)
  let L := insert U S
  let R := insert (neg ℒₒᵣ U) S
  let F₁ := axL (insert s L) s
  let F₂ := axL (insert r L) r
  let l := andIntro L s r F₁ F₂
  let r₀ := unsealImpTwoP.eval ⟪a,U,b,d⟫
  let rr := wkRule R r₀
  let x := cutRule S U l rr
  let y := orIntro G (neg ℒₒᵣ s) (neg ℒₒᵣ a) x
  have hU : IsFormula ℒₒᵣ U := by simp [U,hs,hr]
  have hH : IsFormula ℒₒᵣ H := by simp [H,hs,ha]
  have hG : IsFormulaSet ℒₒᵣ G := by simp [G,hH,hr,hb]
  have hS : IsFormulaSet ℒₒᵣ S := by simp [S,hs,ha,hG]
  have hL : IsFormulaSet ℒₒᵣ L := by simp [L,hU,hS]
  have h1 : PA.DerivationOf F₁ (insert s L) :=
    ⟨by simp [F₁],Theory.Derivation.axL (by simp [hs,hL]) (by simp) (by simp [L,S])⟩
  have h2 : PA.DerivationOf F₂ (insert r L) :=
    ⟨by simp [F₂],Theory.Derivation.axL (by simp [hr,hL]) (by simp) (by simp [L,S,G])⟩
  have hl : PA.DerivationOf l L := ⟨by simp [l],Theory.Derivation.andIntro (by simp [L,U]) h1 h2⟩
  have h₀ := unsealImpTwoP_checked ha hU hb hd
  change PA.DerivationOf r₀ _ at h₀
  have hsub : fstIdx r₀ ⊆ R := by
    rw [h₀.1]
    intro t ht
    simp [R,S,G] at ht ⊢
    tauto
  have hrr : PA.DerivationOf rr R := ⟨by simp [rr],
    Theory.Derivation.wkRule (by simp [R,hU,hS]) hsub ⟨rfl,h₀.2⟩⟩
  have hx : PA.DerivationOf x S := ⟨by simp [x],Theory.Derivation.cutRule hl hrr⟩
  have en : neg ℒₒᵣ H = neg ℒₒᵣ s ^⋎ neg ℒₒᵣ a := neg_and hs.isUFormula ha.isUFormula
  have hymn : neg ℒₒᵣ s ^⋎ neg ℒₒᵣ a ∈ G := by
    rw [←en]
    simp [G]
  have hy : PA.DerivationOf y G := ⟨by simp [y],Theory.Derivation.orIntro hymn hx⟩
  have hde : Derivation (0:V) y := (derivation_empty y).mpr hy.2
  have Hout := sealTransportP_checked hr hH hb hy.1 hde
  have eql : inheritedRegroupP.eval ⟪s,r,a,b,d⟫ = sealTransportP.eval ⟪r,H,b,y⟫ :=
    inheritedRegroupP_eval d hs hr ha
  exact eql.symm ▸ Hout

end
end PropSnd.NumeralRule.FinitePAProof
