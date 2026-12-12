import TruthLib.NonprimeCofinalHull
import TruthLib.NonprimeSkolem

namespace TruthLib.DefinableElements
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.NonprimeSkolem

private def matrixLift {n} (φ : ArithmeticSemisentence (n+1)) :
    ArithmeticSemiformula ℕ (1+n+1+1) :=
  Rewriting.emb (φ ⇜ fun i => #(⟨i.val, by omega⟩ : Fin (1+n+1+1)))

private def witnessBound {n} (φ : ArithmeticSemisentence (n+1)) :
    ArithmeticSemiformula ℕ (1+n+1) :=
  ∼(∃¹ matrixLift φ) ⋎ (matrixLift φ).bexsLT (#(⟨n, by omega⟩ : Fin (1+n+1)))

private theorem prepend_old {M : Type*} [ORingStructure M] {n} (v : Fin n → M) (m b : M)
    (j : Fin n) :
    prepend n v ![m,b] ⟨j.val, by omega⟩ = v j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact ih (v ·.succ) j

private theorem prepend_m {M : Type*} [ORingStructure M] {n} (v : Fin n → M) (m b : M) :
    prepend n v ![m,b] ⟨n, by omega⟩ = m := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (v ·.succ)

private theorem eval_matrixLift {M : Type*} [ORingStructure M] {n}
    (φ : ArithmeticSemisentence (n+1)) (v : Fin n → M) (x m b : M) (f : ℕ → M) :
    (matrixLift φ).Eval (x :> prepend n v ![m,b]) f ↔ M ⊧/(x :> v) φ := by
  simp only [matrixLift, Semiformula.eval_emb, Semiformula.eval_substs]
  have h : (fun (i : Fin (n+1)) =>
      (x :> prepend n v ![m,b]) (⟨i.val, by omega⟩ : Fin (1+n+1+1))) = x :> v := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact prepend_old v m b j
  change (Semiformula.Evalb (fun i : Fin (n+1) => (x :> prepend n v ![m,b]) ⟨i.val, by omega⟩)) φ ↔ _
  rw [h]

private theorem eval_witnessBound {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n}
    (φ : ArithmeticSemisentence (n+1)) (v : Fin n → M) (m b : M) (f : ℕ → M) :
    (witnessBound φ).Eval (prepend n v ![m,b]) f ↔
      ((∃ x, M ⊧/(x :> v) φ) → ∃ x < m, M ⊧/(x :> v) φ) := by
  simp [witnessBound, prepend_m, eval_matrixLift, or_iff_not_imp_left]

/-- Full elementarity of the actual downward hull, from standard-formula
arithmetical collection on internally finite boxes and elementary transport. -/
def cofinalHullElementary {K N : Type} [ORingStructure K] [ORingStructure N]
    [K↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ι : K ≼ₑ[ℒₒᵣ] N) :
    (imageHull ι.emb).carrier ≼ₑ[ℒₒᵣ] N := by
  apply imageHullElementaryOfBound
  intro n φ v hv hex
  obtain ⟨b, hb⟩ := imageHull_tuple_bound ι.emb v hv
  let g : ℕ → K := fun _ => 0
  obtain ⟨m, hm⟩ := pa_box_collect (witnessBound φ) g b
    (fun w _ => by
      classical
      by_cases h : ∃ x : K, K ⊧/(x :> w) φ
      · obtain ⟨x, hx⟩ := h
        exact ⟨x+1, (eval_witnessBound φ w _ _ g).mpr (fun _ => ⟨x, by simp, hx⟩)⟩
      · exact ⟨0, (eval_witnessBound φ w _ _ g).mpr (fun he => (h he).elim)⟩)
    (fun w m m' hh h => (eval_witnessBound φ w m' b g).mpr fun he => by
      obtain ⟨x, hx, hφ⟩ := (eval_witnessBound φ w m b g).mp h he
      exact ⟨x, hx.trans_le hh, hφ⟩)
  have hm' : (box n (witnessBound φ)).Eval ![ι m,ι b] (ι ∘ g) := by
    simpa [Matrix.comp_vecCons''] using (ι.isElementary (φ := box n (witnessBound φ)) trivial ![m,b] g).mpr hm
  have q := (box_eval (witnessBound φ) (ι ∘ g) ![ι m,ι b]).mp hm' v hb
  obtain ⟨x, hx, hφ⟩ := (eval_witnessBound φ v (ι m) (ι b) (ι ∘ g)).mp q hex
  exact ⟨x, ⟨m, hx⟩, hφ⟩
end TruthLib.DefinableElements
