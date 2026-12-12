import PropSnd.NumeralRule.WitnessTupleArithmetic

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open scoped LO.FirstOrder.Arithmetic
open Entailment Entailment.FiniteContext
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiterm V ℒₒᵣ n
local instance paTupleTypedPrepend : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣" => (𝗣𝗔 : ArithmeticTheory).internalize V

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := ℒₒᵣ)

private theorem ctxExElim {Γ : List (F V 0)} {C : F V 0} {M : F V 1}
    (hC : C.shift = C) (hM : Γ ⊢[𝓣] ∃' M)
    (h : (M.free :: Γ.map (fun a : F V 0 => a.shift)) ⊢[𝓣] C) :
    Γ ⊢[𝓣] C := by
  classical
  suffices hImp : Γ ⊢[𝓣] (∃' M) ➝ C from hImp ⨀ hM
  apply C!_of_CNN!
  have hCont : Γ.map (fun a : F V 0 => a.shift) ⊢[𝓣] ∼C ➝ (∼M).free := by
    have hh : Γ.map (fun a : F V 0 => a.shift) ⊢[𝓣] M.free ➝ C := FiniteContext.deduct! h
    have hh' : Γ.map (fun a : F V 0 => a.shift) ⊢[𝓣] ∼C ➝ ∼M.free := Entailment.contra! hh
    simpa [Bootstrapping.Semiformula.free] using hh'
  have hAll := TProof.generalize! (Γ:=∼C :: Γ) (φ:=∼M)
    (by simpa [hC] using (deductInv! hCont))
  simpa using deduct! hAll

private theorem ctxExIntro {Γ : List (F V 0)} (M : F V 1) (t : Tm V 0)
    (h : Γ ⊢[𝓣] M.subst ![t]) : Γ ⊢[𝓣] ∃' M := by
  classical
  suffices hImp : 𝓣 ⊢ M.subst ![t] ➝ ∃' M from (of'! hImp) ⨀ h
  apply Nonempty.intro
  change 𝓣 ⊢! ∼(M.subst ![t]) ⋎ (∃' M)
  apply TDerivation.or
  apply TDerivation.ex' (φ:=M) (t:=t) (H:=by simp)
  exact TDerivation.em (M.subst ![t])

private def tupleBody (M N : F V 1) (G : F V 3) : F V 3 :=
  G.subst ![#'2,#'0,#'1] ⋏ M.subst ![#'1] ⋏ N.subst ![#'0]

private def tupleEx (M N : F V 1) (G : F V 3) : F V 0 :=
  ∃' ∃' ∃' tupleBody M N G

/-- G is written in order t,y,u. Totality is a closed arithmetic
premise; the returned existential uses order y,u,t. The matrices are
arbitrary actual internal syntax, not standardized placeholders. -/
theorem typed_prepend {M N : F V 1} {G : F V 3}
    (hm : M.shift=M) (hn : N.shift=N) (hg : G.shift=G)
    (total : 𝓣 ⊢ ∀' ∀' ∃' G) :
    𝓣 ⊢ (∃' M) ➝ (∃' N) ➝ tupleEx M N G := by
  classical
  apply deduct'!
  apply deduct!
  let C := tupleEx M N G
  change [∃' N, ∃' M] ⊢[𝓣] C
  have hC : C.shift=C := by
    simp [C,tupleEx,tupleBody,Bootstrapping.Semiformula.shift_substs,hm,hn,hg]
  apply ctxExElim hC (M:=M) (by exact FiniteContext.by_axm!)
  let a : Tm V 0 := &'0
  have hMfree : M.free = M.subst ![a] := by
    simp [Bootstrapping.Semiformula.free,hm,a]
  rw [hMfree]
  simp only [List.map_cons,List.map_nil,Bootstrapping.Semiformula.shift_ex,hm,hn]
  apply ctxExElim hC (M:=N) (by exact FiniteContext.by_axm!)
  have hNfree : N.free = N.subst ![a] := by
    simp [Bootstrapping.Semiformula.free,hn,a]
  rw [hNfree]
  let u : Tm V 0 := &'1
  have hu : (M.subst ![a]).shift = M.subst ![u] := by
    simp [Bootstrapping.Semiformula.shift_substs,hm,a,u]
  simp only [List.map_cons,List.map_nil,Bootstrapping.Semiformula.shift_ex,hm,hn,hu]
  let H : F V 1 := G.subst ![#'0, a.bShift, u.bShift]
  have hG : [N.subst ![a], M.subst ![u], ∃' N, ∃' M] ⊢[𝓣] ∃' H := by
    apply of'!
    have h := TProof.specialize₂! (φ:=∃' G) total a u
    simpa [H,Bootstrapping.SemitermVec.q] using h
  apply ctxExElim hC hG
  let uu : Tm V 0 := &'2
  have hHfree : H.free = G.subst ![a,u,uu] := by
    simp [H,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
      Bootstrapping.Semiformula.substs_substs,hg,a,u,uu,one_add_one_eq_two]
  have hUv : (M.subst ![u]).shift = M.subst ![uu] := by
    simp [Bootstrapping.Semiformula.shift_substs,hm,u,uu,one_add_one_eq_two]
  have hNv : (N.subst ![a]).shift = N.subst ![u] := by
    simp [Bootstrapping.Semiformula.shift_substs,hn,a,u]
  simp only [hHfree,hUv,hNv,List.map_cons,List.map_nil,Bootstrapping.Semiformula.shift_ex,hm,hn]
  let A : F V 1 := ∃' ∃' tupleBody M N G
  change _ ⊢[𝓣] ∃' A
  apply ctxExIntro A a
  let B : F V 1 := (∃' tupleBody M N G).subst ![#'0,a.bShift]
  have eB : A.subst ![a] = ∃' B := by simp [A,B,Bootstrapping.SemitermVec.q]
  rw [eB]
  apply ctxExIntro B uu
  let W : F V 1 := (tupleBody M N G).subst ![#'0,uu.bShift,a.bShift]
  have eW : B.subst ![uu] = ∃' W := by
    simp [B,W,Bootstrapping.SemitermVec.q,Bootstrapping.Semiformula.substs_substs,a,uu]
  rw [eW]
  apply ctxExIntro W u
  have eBody : W.subst ![u] =
      G.subst ![a,u,uu] ⋏ M.subst ![uu] ⋏ N.subst ![u] := by
    simp [W,tupleBody,Bootstrapping.Semiformula.substs_substs,a,uu,u]
  rw [eBody]
  exact K!_intro (by exact FiniteContext.by_axm!) (K!_intro (by exact FiniteContext.by_axm!) (by exact FiniteContext.by_axm!))

end
end PropSnd.NumeralRule.WitnessTable
