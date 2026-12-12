import TruthLib.RigidityArithmeticUpperCutTableTerms
import TruthLib.RigidityArithmeticUpperCutCSLeaf
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable (U : Theory L) [U.Δ₁] [𝗘𝗤 L ⪯ U]
variable (ax : ∀ p : M, p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class → p ∈ U.Δ₁Class)
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hU : ∀ q ∈ U.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) U (fun p : M => oracle.Evalb ![p]))
local notation "Hh" => RelativeHenkinSet U ι hι ind oracle
local notation "Dh" => RelativeDomain U ι hι ind oracle

open SatBlock
local notation "Sh" => RelativeHenkinSatisfies U ι hι ind oracle

local notation "Ar" => relativeCutORing U ι hι ind oracle hU hA h0
local notation "vv" => cutInterpTermValue U ax ι hι ind oracle hU hA h0
local notation "Lc" => literalCutSat U ι hι ind oracle
set_option linter.style.haveILetI false
local notation "NN" => relativeModelStructure U ι hι ind oracle hU hA h0
local notation "Rv" => relativeTermValue U ι hι ind oracle hU hA h0
local notation "point" => relativeCutPoint U ι hι ind oracle hU hA h0
local notation "tr" => cutTableTranslate
include ax hU hA h0 in
theorem cutTable_tuple (a : M) {n : ℕ} (P : Bootstrapping.Semiformula M L n)
    (v : Fin n → Term M L) :
    Hh (tr a (P.subst v).val) ↔ Hh (tr a (P.subst
      (fun i => (Bootstrapping.Semiterm.fvar (vv a (v i)).val : Term M L))).val) := by
  induction n with
  | zero =>
    have he : (fun i => (Bootstrapping.Semiterm.fvar (vv a (v i)).val : Term M L)) = v :=
      Subsingleton.elim _ _
    rw [he]
  | succ n ih =>
    let w : Fin n → Term M L := Matrix.vecTail v
    let u := fun i => (Bootstrapping.Semiterm.fvar (vv a (v i)).val : Term M L)
    let B := P.subst (Bootstrapping.SemitermVec.q w)
    have h₁ : Hh (tr a (P.subst (v 0 :> w)).val) ↔
        Hh (tr a (P.subst (u 0 :> w)).val) := by
      conv_lhs => rw [←Semiformula.substs_q_substs_single]
      conv_rhs => rw [←Semiformula.substs_q_substs_single]
      have h₂ := cutProof_substitute U ax ι hι ind oracle hU hA h0 a (v 0)
        (Bootstrapping.Semiformula.isSemiformula_one B)
      simpa only [B,u,Bootstrapping.Semiformula.val_substs,Bootstrapping.SemitermVec.val_cons,
        Bootstrapping.SemitermVec.val_nil,Bootstrapping.Semiterm.fvar_val,substs1] using h₂
    let Q := P.subst (((u 0).subst ![]) :> fun i : Fin n => Bootstrapping.Semiterm.bvar i)
    have hq (z : Fin n → Term M L) : Q.subst z = P.subst (u 0 :> z) := by
      rw [show Q = P.subst (((u 0).subst ![]) :> fun i : Fin n => Bootstrapping.Semiterm.bvar i)
        from rfl, Bootstrapping.Semiformula.substs_substs]
      congr 1
      funext i
      cases i using Fin.cases with
      | zero =>
        change ((u 0).subst (![] : Bootstrapping.SemitermVec M L 0 n)).subst z = u 0
        rw [Bootstrapping.Semiterm.substs_substs]
        simp
      | succ i => simp
    have h₂ := ih Q w
    rw [hq,hq] at h₂
    have h₃ := h₁.trans h₂
    have ev : (v 0 :> w) = v := Matrix.cons_head_tail v
    have eu : (u 0 :> fun i => (Bootstrapping.Semiterm.fvar (vv a (w i)).val : Term M L)) = u :=
      Matrix.cons_head_tail u
    rw [ev,eu] at h₃
    exact h₃

include ax hU hA h0 in
theorem cutTable_value_func_names (a : M) {k : ℕ} (F : L.Func k) (v : Fin k → Term M L) :
    vv a (Bootstrapping.Semiterm.func F v) = vv a (Bootstrapping.Semiterm.func F
      (fun i => Bootstrapping.Semiterm.fvar (vv a (v i)).val)) := by
  let x := vv a (Bootstrapping.Semiterm.func F v)
  let P : Bootstrapping.Semiformula M L k := Semiformula.equal
    (Bootstrapping.Semiterm.func F Bootstrapping.Semiterm.bvar) (Bootstrapping.Semiterm.fvar x.val)
  have h := cutTable_tuple U ax ι hι ind oracle hU hA h0 a P v
  simp only [P,Bootstrapping.Semiformula.substs_equal,Bootstrapping.Semiterm.substs_func,
    Bootstrapping.Semiterm.substs_vecMap_bvar_id,Bootstrapping.Semiterm.substs_fvar,
    cutTable_eq_closed U ax ι hι ind oracle hU hA h0,cutTable_fvar U ax ι hι ind oracle hU hA h0] at h
  exact (h.mp rfl).symm

local notation "J" => fun a => cutFirstInterpretation (Tarski.Structure.lMap inclusion NN) (point a) (Lc a)

include ax hU hA h0 in
theorem cutTable_value_func (a : M) {k : ℕ} (F : L.Func k) (v : Fin k → Term M L) :
    vv a (Bootstrapping.Semiterm.func F v) =
      @Tarski.Structure.func L Dh ((J) a) k F (vv a ∘ v) := by
  rw [cutTable_value_func_names U ax ι hι ind oracle hU hA h0 a F v]
  rcases F with F|F
  · let w : Fin k → Term M L := fun i => Bootstrapping.Semiterm.fvar (vv a (v i)).val
    let r : Fin k → Term M ℒₒᵣ := fun i => Bootstrapping.Semiterm.fvar (vv a (v i)).val
    have he : (Bootstrapping.Semiterm.func (show L.Func k from .inl F) w).val =
        (Bootstrapping.Semiterm.func F r).val := by
      rw [Semiterm.func_val,Semiterm.func_val]
      have hq : (⌜(show L.Func k from .inl F)⌝ : M) = ⌜F⌝ := by
        rw [quote_func_def,quote_func_def]
        cases F <;> rfl
      rw [hq]
      rfl
    apply cutTable_old_value U ax ι hι ind oracle hU hA h0
    rw [show (Bootstrapping.Semiterm.func (show L.Func k from .inl F)
      (fun i => (Bootstrapping.Semiterm.fvar (vv a (v i)).val : Term M L))).val =
        (Bootstrapping.Semiterm.func F r).val from he]
    exact (Bootstrapping.Semiterm.func F r).isSemiterm
  · cases F
    have he : (Bootstrapping.Semiterm.func (show L.Func 0 from .inr .cutoff)
        (fun i => (Bootstrapping.Semiterm.fvar (vv a (v i)).val : Term M L))) = cutName := by
      ext
      simp [cutName,cutoffTerm]
      rfl
    rw [he]
    exact cutTable_cutoff U ax ι hι ind oracle hU hA h0 a

end TruthLib.RigidityArithmeticUpper.CutLanguage

