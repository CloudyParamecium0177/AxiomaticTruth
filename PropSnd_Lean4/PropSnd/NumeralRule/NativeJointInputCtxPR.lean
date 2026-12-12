import PropSnd.NumeralRule.NativeOrAbsorbFreshPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof NativeContextMPPR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

open private impUse from PropSnd.NumeralRule.NativeStepTerminalCompose
private def slot : ℕ → Program
 | 0 => .arg
 | n+1 => .snd (slot n)
private def get (n : ℕ) := Program.fst (slot n)

/-- Given the actual checked conversion g → a → f, use both literals
already present in the current context to derive f in that context. -/
def inputFreshCtxP : Program :=
  let S := get 0
  let g := get 1
  let a := get 2
  let f := get 3
  let d := slot 4
  let i := Program.plus (.pair (.constant 5) (.pair (.call nativeNegProgram a) f)) .one
  let t := Program.ins f S
  let l := impUse (.ins i t) g i d
  let r := Program.plus (.pair (.ins a t) (.pair .zero a)) .one
  .call contextMPP (.pair a (.pair f (.pair t (.pair l r))))

theorem inputFreshCtxP_primrec : Primrec (Native.run inputFreshCtxP) := Native.run_primrec _

attribute [local irreducible] nativeNegProgram contextMPP in
theorem inputFreshCtxP_checked {S g a f d : V} (hS : IsFormulaSet ℒₒᵣ S)
    (hg : IsFormula ℒₒᵣ g) (ha : IsFormula ℒₒᵣ a) (hf : IsFormula ℒₒᵣ f)
    (hG : neg ℒₒᵣ g ∈ S) (hA : neg ℒₒᵣ a ∈ S)
    (hd : Proof 0 d (neg ℒₒᵣ g ^⋎ neg ℒₒᵣ a ^⋎ f)) :
    PA.DerivationOf (inputFreshCtxP.eval ⟪S,g,a,f,d⟫) (insert f S) := by
  let I := neg ℒₒᵣ a ^⋎ f
  let T := insert f S
  let U := insert I T
  let use := impUse (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))
  let l := use.eval ⟪U,g,I,d⟫
  let r := axL (insert a T) a
  have hT : IsFormulaSet ℒₒᵣ T := by simp [T,hf,hS]
  have hI : IsFormula ℒₒᵣ I := by simp [I,ha,hf]
  have hU : IsFormulaSet ℒₒᵣ U := by simp [U,hI,hT]
  have hl := impUse_ok (s:=U) hU hg hI (by simp [U,T,hG]) (by simp [U]) hd
  have hr : PA.DerivationOf r (insert a T) :=
    ⟨by simp [r],Theory.Derivation.axL (by simp [ha,hT]) (by simp) (by simp [T,hA])⟩
  have hm : PA.DerivationOf (contextMPP.eval ⟪a,f,T,l,r⟫) T :=
    contextMPP_checked ha hf hT (by simp [T]) ((derivation_empty _).mp hl.2)
      (by rw [hl.1]) hr.2 (by rw [hr.1])
  have e : nativeNegProgram.eval a = neg ℒₒᵣ a := nativeNegCode_exact ha.isUFormula
  simpa [inputFreshCtxP,get,slot,e,l,r,I,T,U,impUse,use,axL,qqOr] using hm

/-- Reinsert the inherited disjunct after the fresh case succeeds.
The input sequent need not be extensionally disjoint from its goal. -/
def promoteFreshCtxP : Program :=
  let S := get 0
  let a := get 1
  let f := get 2
  let d := slot 3
  let u := Program.plus (.pair (.ins a (.ins f S)) (.pair (.constant 6) d)) .one
  .plus (.pair S (.pair (.constant 3) (.pair a (.pair f u)))) .one

theorem promoteFreshCtxP_checked {S a f d : V} (hS : IsFormulaSet ℒₒᵣ S)
    (ha : IsFormula ℒₒᵣ a) (hf : IsFormula ℒₒᵣ f) (h : a ^⋎ f ∈ S)
    (hd : PA.DerivationOf d (insert f S)) :
    PA.DerivationOf (promoteFreshCtxP.eval ⟪S,a,f,d⟫) S := by
  let U := insert a (insert f S)
  have hU : IsFormulaSet ℒₒᵣ U := by simp [U,ha,hf,hS]
  have hs : insert f S ⊆ U := by intro v hv; simp [U,hv]
  have hw : PA.DerivationOf (wkRule U d) U :=
    ⟨by simp, Theory.Derivation.wkRule hU hs hd⟩
  have he : PA.DerivationOf (orIntro S a f (wkRule U d)) S :=
    ⟨by simp, Theory.Derivation.orIntro h hw⟩
  simpa [promoteFreshCtxP,get,slot,orIntro,wkRule,U] using he

end
end PropSnd.NumeralRule.NativeJointTerminal

