import PropSnd.NumeralRule.FinitePremiseReverse
import PropSnd.NumeralRule.NativeNegPR

namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private SequentProof seq_weaken from PropSnd.NumeralRule.FinitePremiseReverse

private def bin (p q : Program) := Program.plus (.pair (.constant 5) (.pair p q)) .one

private def node (s : Program) (i : Nat) (tail : Program) :=
  Program.plus (.pair s (.pair (.constant i) tail)) .one

/-- Input ⟪p,a,b,d⟫ with d a checked derivation of the actual three-element
sequent {¬p,¬a,b}. Introduce the two specified implications, with b as
the final consequent. -/
def sealTransportP : Program :=
  let p := Program.fst .arg
  let a := Program.fst (.snd .arg)
  let b := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let np := Program.call nativeNegProgram p
  let na := Program.call nativeNegProgram a
  let I := bin np b
  let O := bin na I
  let S := Program.ins O .zero
  let E := Program.ins na (.ins I S)
  let R := Program.ins np (.ins b E)
  let d₀ := node R 6 d
  let d₁ := node E 3 (.pair np (.pair b d₀))
  node S 3 (.pair na (.pair I d₁))

theorem sealTransportP_primrec : Primrec (Native.run sealTransportP) :=
  Native.run_primrec _

theorem sealTransportP_checked {K p a b d : V}
    (hp : IsFormula ℒₒᵣ p) (ha : IsFormula ℒₒᵣ a) (hb : IsFormula ℒₒᵣ b)
    (h : fstIdx d = insert (neg ℒₒᵣ p) (insert (neg ℒₒᵣ a) ({b}:V)))
    (hd : Derivation K d) :
    Proof K (sealTransportP.eval ⟪p,a,b,d⟫)
      (qqOr (neg ℒₒᵣ a) (qqOr (neg ℒₒᵣ p) b)) := by
  let np := neg ℒₒᵣ p
  let na := neg ℒₒᵣ a
  let I := qqOr np b
  let O := qqOr na I
  let S : V := {O}
  let E : V := insert na (insert I S)
  let R : V := insert np (insert b E)
  let d₀ := wkRule R d
  let d₁ := orIntro E np b d₀
  let d₂ := orIntro S na I d₁
  have hI : IsFormula ℒₒᵣ I := by simp [I,np,hp,hb]
  have hO : IsFormula ℒₒᵣ O := by simp [O,na,ha,hI]
  have hE : IsFormulaSet ℒₒᵣ E := by simp [E,S,na,ha,hI,hO]
  have hR : IsFormulaSet ℒₒᵣ R := by simp [R,np,hp,hb,hE]
  have hsub : insert np (insert na ({b}:V)) ⊆ R := by
    intro x hx
    simp [R,E] at hx ⊢
    tauto
  have hf₀ : SequentProof K d₀ R := seq_weaken hR hsub ⟨h,hd⟩
  have hf₁ : Derivation K d₁ :=
    (derivation_cases _ _).mpr ⟨by simp [d₁,hE],
      .inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,by simp [E,I],hf₀⟩)))⟩
  have hf₂ : Derivation K d₂ :=
    (derivation_cases _ _).mpr ⟨by simp [d₂,S,hO],
      .inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,by simp [S,O],⟨by simp [d₁,E],hf₁⟩⟩)))⟩
  have enp : nativeNegProgram.eval p = np := nativeNegCode_exact hp.isUFormula
  have ena : nativeNegProgram.eval a = na := nativeNegCode_exact ha.isUFormula
  have e : sealTransportP.eval ⟪p,a,b,d⟫ = d₂ := by
    simp [sealTransportP,bin,node,enp,ena,qqOr,orIntro,wkRule,E,R,S,O,I,d₀,d₁,d₂,
      singleton_eq_insert,emptyset_def]
  rw [e]
  exact ⟨by simp [d₂,S,O,np,na,I],hf₂⟩

end
end PropSnd.NumeralRule.FinitePAProof
