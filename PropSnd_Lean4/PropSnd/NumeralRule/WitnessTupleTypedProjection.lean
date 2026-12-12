import PropSnd.NumeralRule.WitnessTupleTypedLink
import PropSnd.NumeralRule.NativeOpenFormulaProgram

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped LO.FirstOrder.Arithmetic
open Entailment Entailment.FiniteContext
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000
local instance paTupleProj : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
local instance eqTupleProj : (𝗘𝗤 : ArithmeticTheory) ⪯ 𝗣𝗔 :=
  Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁)) (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
set_option quotPrecheck false in
local notation "𝓣" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) := Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) := Bootstrapping.Semiterm V ℒₒᵣ n
open private ctxExElim tupleBody from PropSnd.NumeralRule.WitnessTupleTypedPrepend

open private bShift_closed from PropSnd.NumeralRule.NativeOpenFormulaProgram

private theorem raw_closed_subst (t : Tm V 0) (w : V) :
    termSubst ℒₒᵣ w t.val = t.val :=
  termSubst_eq_self (L:=ℒₒᵣ) (n:=0) (by simp) (fun i hi => ((zero_le i).not_gt hi).elim)

private theorem double_bshift_val (t : Tm V 0) : t.bShift.bShift.val = t.val := by
  change termBShift ℒₒᵣ (termBShift ℒₒᵣ t.val) = t.val
  have e : termBShift ℒₒᵣ t.val = t.val := bShift_closed t.val (by simp)
  rw [e,e]

@[simp] private theorem bShift2_substs2_0 (t : Tm V 0)
    (w : Bootstrapping.SemitermVec V ℒₒᵣ 2 0) :
    t.bShift.bShift.subst w = t := by
  ext
  change termSubst ℒₒᵣ (SemitermVec.val w) t.bShift.bShift.val = _
  rw [double_bshift_val,raw_closed_subst]

@[simp] private theorem bShift2_substs2_1 (t : Tm V 0)
    (w : Bootstrapping.SemitermVec V ℒₒᵣ 2 1) :
    t.bShift.bShift.subst w = t.bShift := by
  ext
  change termSubst ℒₒᵣ (SemitermVec.val w) t.bShift.bShift.val = _
  rw [double_bshift_val,raw_closed_subst]
  exact (bShift_closed t.val (by simp)).symm

/-- Ordinary syntactic projection for a fixed tuple name. The graph
supplies the two equalities on its own operands; arbitrary internal
formulas participate only through the actual PA equality rule. -/
theorem typed_tuple_projection {M N : F V 1} {G : F V 3}
    {τ α ω : Tm V 0}
    (hM : M.shift=M) (hN : N.shift=N) (hG : G.shift=G)
    (hτ : τ.shift=τ) (hα : α.shift=α) (hω : ω.shift=ω)
    (hGraph : 𝓣 ⊢ ∀' ∀' (G.subst ![τ.bShift.bShift,#'0,#'1] ➝
      ((#'0 ≐ α.bShift.bShift) ⋏ (#'1 ≐ ω.bShift.bShift)))) :
    𝓣 ⊢ (∃' ∃' (tupleBody M N G).subst ![#'0,#'1,τ.bShift.bShift]) ➝
      M.subst ![ω] ⋏ N.subst ![α] := by
  classical
  let C := M.subst ![ω] ⋏ N.subst ![α]
  let P : F V 2 := (tupleBody M N G).subst ![#'0,#'1,τ.bShift.bShift]
  have hC : C.shift=C := by
    simp [C, Bootstrapping.Semiformula.shift_substs,hM,hN,hα,hω]
  have hP : P.shift=P := by
    simp [P,tupleBody,Bootstrapping.Semiformula.shift_substs,hM,hN,hG,←Semiterm.bShift_shift_comm,hτ]
  apply deduct'!
  change [∃' ∃' P] ⊢[𝓣] C
  apply ctxExElim hC (M:=∃' P) (by exact by_axm₀!)
  let u : Tm V 0 := &'0
  let D : F V 1 := P.subst ![#'0,u.bShift]
  have hD : (∃' P).free = ∃' D := by
    simp [D,Bootstrapping.Semiformula.free,hP,u,Bootstrapping.SemitermVec.q]
  rw [hD]
  apply ctxExElim hC (M:=D) (by exact by_axm₀!)
  let a : Tm V 0 := &'0
  let u' : Tm V 0 := &'1
  let G' := G.subst ![τ,a,u']
  let M' := M.subst ![u']
  let N' := N.subst ![a]
  have shapeP : P = G.subst ![τ.bShift.bShift,#'0,#'1] ⋏ M.subst ![#'1] ⋏ N.subst ![#'0] := by
    simp [P,tupleBody,Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail]
  have shapeD : D = G.subst ![τ.bShift,#'0,u.bShift] ⋏ M.subst ![u.bShift] ⋏ N.subst ![#'0] := by
    simp [D,shapeP,Bootstrapping.Semiformula.substs_substs,
      Matrix.vecHead,Matrix.vecTail,Function.comp_def]
  have hDfree : D.free = G' ⋏ M' ⋏ N' := by
    simp [shapeD,G',M',N',a,u,u',Bootstrapping.Semiformula.free,
      Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
      ←Semiterm.bShift_shift_comm, hG,hτ,hM,hN]
  rw [hDfree]
  let Γ : List (F V 0) := (G' ⋏ M' ⋏ N') :: ((∃' D) :: [∃' ∃' P].map (fun x : F V 0 => x.shift)).map (fun x : F V 0 => x.shift)
  change Γ ⊢[𝓣] C
  have hTriple : Γ ⊢[𝓣] G' ⋏ M' ⋏ N' := by exact by_axm₀!
  have hPair : Γ ⊢[𝓣] M' ⋏ N' := K!_right hTriple
  have hz₀ : Γ ⊢[𝓣] (a ≐ α) ⋏ (u' ≐ ω) := by
    have hI : 𝓣 ⊢ G' ➝ ((a ≐ α) ⋏ (u' ≐ ω)) := by
      simpa [G',Bootstrapping.Semiformula.substs_substs, Matrix.vecTail, Matrix.vecHead, Function.comp_def] using TProof.specialize₂! hGraph a u'
    exact of'! hI ⨀ K!_left hTriple
  have hl : Γ ⊢[𝓣] M.subst ![ω] :=
    of'! (replace 𝗣𝗔 M u' ω) ⨀ K!_right hz₀ ⨀ K!_left hPair
  have hr : Γ ⊢[𝓣] N.subst ![α] :=
    of'! (replace 𝗣𝗔 N a α) ⨀ K!_left hz₀ ⨀ K!_right hPair
  exact K!_intro hl hr

theorem typed_tuple_graph_empty {M N : F V 1} {G : F V 3}
    {τ : Tm V 0}
    (hM : M.shift=M) (hN : N.shift=N) (hG : G.shift=G)
    (hτ : τ.shift=τ)
    (hGraph : 𝓣 ⊢ ∀' ∀' (∼(G.subst ![τ.bShift.bShift,#'0,#'1]))) :
    𝓣 ⊢ (∃' ∃' (tupleBody M N G).subst ![#'0,#'1,τ.bShift.bShift]) ➝
      (⊥ : F V 0) := by
  classical
  let C : F V 0 := ⊥
  let P : F V 2 := (tupleBody M N G).subst ![#'0,#'1,τ.bShift.bShift]
  have hC : C.shift=C := by
    simp [C]
  have hP : P.shift=P := by
    simp [P,tupleBody,Bootstrapping.Semiformula.shift_substs,hM,hN,hG,←Semiterm.bShift_shift_comm,hτ]
  apply deduct'!
  change [∃' ∃' P] ⊢[𝓣] C
  apply ctxExElim hC (M:=∃' P) (by exact by_axm₀!)
  let u : Tm V 0 := &'0
  let D : F V 1 := P.subst ![#'0,u.bShift]
  have hD : (∃' P).free = ∃' D := by
    simp [D,Bootstrapping.Semiformula.free,hP,u,Bootstrapping.SemitermVec.q]
  rw [hD]
  apply ctxExElim hC (M:=D) (by exact by_axm₀!)
  let a : Tm V 0 := &'0
  let u' : Tm V 0 := &'1
  let G' := G.subst ![τ,a,u']
  let M' := M.subst ![u']
  let N' := N.subst ![a]
  have shapeP : P = G.subst ![τ.bShift.bShift,#'0,#'1] ⋏ M.subst ![#'1] ⋏ N.subst ![#'0] := by
    simp [P,tupleBody,Bootstrapping.Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail]
  have shapeD : D = G.subst ![τ.bShift,#'0,u.bShift] ⋏ M.subst ![u.bShift] ⋏ N.subst ![#'0] := by
    simp [D,shapeP,Bootstrapping.Semiformula.substs_substs,
      Matrix.vecHead,Matrix.vecTail,Function.comp_def]
  have hDfree : D.free = G' ⋏ M' ⋏ N' := by
    simp [shapeD,G',M',N',a,u,u',Bootstrapping.Semiformula.free,
      Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
      ←Semiterm.bShift_shift_comm, hG,hτ,hM,hN]
  rw [hDfree]
  let Γ : List (F V 0) := (G' ⋏ M' ⋏ N') :: ((∃' D) :: [∃' ∃' P].map (fun x : F V 0 => x.shift)).map (fun x : F V 0 => x.shift)
  change Γ ⊢[𝓣] C
  have hTriple : Γ ⊢[𝓣] G' ⋏ M' ⋏ N' := by exact by_axm₀!
  have hn : 𝓣 ⊢ ∼G' := by
    simpa [G',Bootstrapping.Semiformula.substs_substs, Matrix.vecTail, Matrix.vecHead, Function.comp_def]
      using TProof.specialize₂! hGraph a u'
  exact of'! CCN! ⨀ K!_left hTriple ⨀ of'! hn

/-- The final equality wrapper can be removed at a literal closed name. -/
theorem typed_tuple_link_project {M : F V 1} {τ : Tm V 0}
    (hM : M.shift=M) (hτ : τ.shift=τ) :
    𝓣 ⊢ (∃' ((#'0 ≐ τ.bShift) ⋏ M)) ➝ M.subst ![τ] := by
  classical
  let C := M.subst ![τ]
  let P : F V 1 := (#'0 ≐ τ.bShift) ⋏ M
  have hs : C.shift=C := by simp [C,Bootstrapping.Semiformula.shift_substs,hM,hτ]
  apply deduct'!
  change [∃' P] ⊢[𝓣] C
  apply ctxExElim hs (M:=P) (by exact by_axm₀!)
  let a : Tm V 0 := &'0
  have e : P.free = (a ≐ τ) ⋏ M.subst ![a] := by
    simp [P,Bootstrapping.Semiformula.free,←Semiterm.bShift_shift_comm,hτ,hM,a]
  rw [e]
  have hPair : (((a ≐ τ) ⋏ M.subst ![a]) :: [∃' P].map (fun x : F V 0 => x.shift)) ⊢[𝓣]
      (a ≐ τ) ⋏ M.subst ![a] := by exact by_axm₀!
  exact of'! (replace 𝗣𝗔 M a τ) ⨀ K!_left hPair ⨀ K!_right hPair

end
end PropSnd.NumeralRule.WitnessTable
