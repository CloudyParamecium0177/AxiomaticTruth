import PropSnd.NumeralRule.FinitePAProofEmpty
import PropSnd.NumeralRule.NativeNegPR

namespace PropSnd.NumeralRule.NativeJointTerminal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 3500
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

private def implicationP (p q : Program) : Program :=
  .plus (.pair (.constant 5) (.pair (.call nativeNegProgram p) q)) .one
private def withNeg (p S : Program) : Program :=
  .ins (.call nativeNegProgram p) S
private def nodeI (S : Program) (tag : ℕ) (d : Program) : Program :=
  .plus (.pair S (.pair (.constant tag) d)) .one
private def sealOne (S p q d : Program) : Program :=
  let Y := .ins (implicationP p q) S
  let W := withNeg p (.ins q Y)
  nodeI Y 3 (.pair (.call nativeNegProgram p) (.pair q (nodeI W 6 d)))

private theorem implicationP_eval (p q : Program) (x : V)
    (h : IsFormula ℒₒᵣ (p.eval x)) :
    (implicationP p q).eval x = neg ℒₒᵣ (p.eval x) ^⋎ q.eval x := by
  have e : nativeNegProgram.eval (p.eval x) = neg ℒₒᵣ (p.eval x) := nativeNegCode_exact h.isUFormula
  simp [implicationP,qqOr,e]

private theorem withNeg_eval (p S : Program) (x : V)
    (h : IsFormula ℒₒᵣ (p.eval x)) :
    (withNeg p S).eval x = insert (neg ℒₒᵣ (p.eval x)) (S.eval x) := by
  have e : nativeNegProgram.eval (p.eval x) = neg ℒₒᵣ (p.eval x) := nativeNegCode_exact h.isUFormula
  simp [withNeg,e]

private theorem sealOne_checked (S p q d : Program) (x : V)
    (hS : IsFormulaSet ℒₒᵣ (S.eval x))
    (hp : IsFormula ℒₒᵣ (p.eval x)) (hq : IsFormula ℒₒᵣ (q.eval x))
    (hd : PA.DerivationOf (d.eval x)
      (insert (q.eval x) (insert (neg ℒₒᵣ (p.eval x)) (S.eval x)))) :
    PA.DerivationOf ((sealOne S p q d).eval x)
      (insert (neg ℒₒᵣ (p.eval x) ^⋎ q.eval x) (S.eval x)) := by
  let a := p.eval x
  let b := q.eval x
  let c := S.eval x
  let y := insert (neg ℒₒᵣ a ^⋎ b) c
  let z := insert (neg ℒₒᵣ a) (insert b y)
  let f := wkRule z (d.eval x)
  have hy : IsFormulaSet ℒₒᵣ y := by simp [y,a,b,c,hp,hq,hS]
  have hz : IsFormulaSet ℒₒᵣ z := by simp [z,a,b,hp,hq,hy]
  have hs : fstIdx (d.eval x) ⊆ z := by
    rw [hd.1]
    intro t ht
    simp [z,y,a,b,c] at ht ⊢
    tauto
  have hf : PA.DerivationOf f z :=
    ⟨by simp [f],Theory.Derivation.wkRule hz hs ⟨rfl,hd.2⟩⟩
  have hf' : PA.DerivationOf (orIntro y (neg ℒₒᵣ a) b f) y :=
    ⟨by simp,Theory.Derivation.orIntro (by simp [y]) hf⟩
  have en : nativeNegProgram.eval (p.eval x) = neg ℒₒᵣ (p.eval x) := nativeNegCode_exact hp.isUFormula
  have ed : (sealOne S p q d).eval x = orIntro y (neg ℒₒᵣ a) b f := by
    simp [sealOne,nodeI,withNeg,implicationP,en,y,z,a,b,c,f,qqOr,wkRule,orIntro]
  rw [ed]
  exact hf'

private def implList (C : Program) (ps : List Program) : Program :=
  ps.foldr implicationP C
private def localAssumptions (S : Program) (ps : List Program) : Program :=
  ps.foldl (fun t p => withNeg p t) S
private def sealFinite (S C d : Program) : List Program → Program
  | [] => d
  | p::ps => sealOne S p (implList C ps) (sealFinite (withNeg p S) C d ps)

private theorem implList_legal (C : Program) (ps : List Program) (x : V)
    (hC : IsFormula ℒₒᵣ (C.eval x))
    (hP : ∀ p ∈ ps, IsFormula ℒₒᵣ (p.eval x)) :
    IsFormula ℒₒᵣ ((implList C ps).eval x) := by
  induction ps with
  | nil => exact hC
  | cons p ps ih =>
    have hp := hP p (by simp)
    have hs := ih (fun a ha => hP a (by simp [ha]))
    change IsFormula ℒₒᵣ ((implicationP p (implList C ps)).eval x)
    rw [implicationP_eval p (implList C ps) x hp]
    simp [hp,hs]

private theorem sealFinite_checked (S C d : Program) (ps : List Program) (x : V)
    (hS : IsFormulaSet ℒₒᵣ (S.eval x)) (hC : IsFormula ℒₒᵣ (C.eval x))
    (hP : ∀ p ∈ ps, IsFormula ℒₒᵣ (p.eval x))
    (hd : PA.DerivationOf (d.eval x)
      (insert (C.eval x) ((localAssumptions S ps).eval x))) :
    PA.DerivationOf ((sealFinite S C d ps).eval x)
      (insert ((implList C ps).eval x) (S.eval x)) := by
  induction ps generalizing S with
  | nil => exact hd
  | cons p ps ih =>
    have hp := hP p (by simp)
    have hPs : ∀ a ∈ ps, IsFormula ℒₒᵣ (a.eval x) := fun a ha => hP a (by simp [ha])
    have hq := implList_legal C ps x hC hPs
    have hS' : IsFormulaSet ℒₒᵣ ((withNeg p S).eval x) := by rw [withNeg_eval p S x hp]; simp [hp,hS]
    have hh := ih (withNeg p S) hS' hPs hd
    rw [withNeg_eval p S x hp] at hh
    have h := sealOne_checked S p (implList C ps) (sealFinite (withNeg p S) C d ps) x hS hp hq hh
    change PA.DerivationOf _ (insert ((implicationP p (implList C ps)).eval x) (S.eval x))
    rw [implicationP_eval p (implList C ps) x hp]
    exact h

private def fHyp : ℕ → Program
  | 0 => .arg
  | n+1 => .snd (fHyp n)
private def hypotheses : List Program := [.fst (fHyp 0),.fst (fHyp 1),.fst (fHyp 2),.fst (fHyp 3),.fst (fHyp 4)]

/-- Close precisely the five actual antecedents of the openRankAnd
successor body. Input ⟪graph, sentP, sentQ, rankP, rankQ, rankR, d⟫. -/
def sealRankAndFiveP : Program :=
  sealFinite .zero (.fst (fHyp 5)) (fHyp 6) hypotheses

theorem sealRankAndFiveP_primrec : Primrec (Native.run sealRankAndFiveP) := Native.run_primrec _

theorem sealRankAndFiveP_checked {J sP sQ A B C d : V}
    (hJ : IsFormula ℒₒᵣ J) (hsP : IsFormula ℒₒᵣ sP) (hsQ : IsFormula ℒₒᵣ sQ)
    (hA : IsFormula ℒₒᵣ A) (hB : IsFormula ℒₒᵣ B) (hC : IsFormula ℒₒᵣ C)
    (hd : PA.DerivationOf d
      (insert C (insert (neg ℒₒᵣ B) (insert (neg ℒₒᵣ A)
        (insert (neg ℒₒᵣ sQ) (insert (neg ℒₒᵣ sP) ({neg ℒₒᵣ J}:V))))))) :
    PA.Proof (sealRankAndFiveP.eval ⟪J,sP,sQ,A,B,C,d⟫)
      (neg ℒₒᵣ J ^⋎ neg ℒₒᵣ sP ^⋎ neg ℒₒᵣ sQ ^⋎ neg ℒₒᵣ A ^⋎ neg ℒₒᵣ B ^⋎ C) := by
  let x : V := ⟪J,sP,sQ,A,B,C,d⟫
  have hP : ∀ p ∈ hypotheses, IsFormula ℒₒᵣ (p.eval x) := by
    intro p h
    simp only [hypotheses,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · simpa [fHyp,x] using hJ
    · simpa [fHyp,x] using hsP
    · simpa [fHyp,x] using hsQ
    · simpa [fHyp,x] using hA
    · simpa [fHyp,x] using hB
  have h0 : IsFormulaSet ℒₒᵣ (Program.zero.eval x) := by change IsFormulaSet ℒₒᵣ (∅ : V); simp
  have hc : IsFormula ℒₒᵣ ((Program.fst (fHyp 5)).eval x) := by simpa [fHyp,x] using hC
  have hh := sealFinite_checked .zero (.fst (fHyp 5)) (fHyp 6) hypotheses x h0 hc hP
  have eN (v : V) (hv : IsFormula ℒₒᵣ v) : nativeNegProgram.eval v = neg ℒₒᵣ v := nativeNegCode_exact hv.isUFormula
  have hd' : PA.DerivationOf ((fHyp 6).eval x)
      (insert ((Program.fst (fHyp 5)).eval x) ((localAssumptions .zero hypotheses).eval x)) := by
    simpa [localAssumptions,hypotheses,withNeg,fHyp,x,eN J hJ,eN sP hsP,eN sQ hsQ,eN A hA,eN B hB,
      ←emptyset_def] using hd
  have h := hh hd'
  simpa [sealRankAndFiveP,implList,hypotheses,fHyp,x,implicationP,qqOr,
    eN J hJ,eN sP hsP,eN sQ hsQ,eN A hA,eN B hB,←emptyset_def] using h

end
end PropSnd.NumeralRule.NativeJointTerminal

