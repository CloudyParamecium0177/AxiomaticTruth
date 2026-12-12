import TruthLib.RigidityArithmeticUpperSatFixedOracleSyntax
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def FixedSatSyntax.rew {n m : ℕ} (ω : Rew ℒₒᵣ Empty n Empty m) :
    FixedSatSyntax n → FixedSatSyntax m
  | .arithmetic φ => .arithmetic (ω ▹ φ)
  | .sat t u => .sat (ω t) (ω u)
  | .neg φ => .neg (φ.rew ω)
  | .and φ ψ => .and (φ.rew ω) (ψ.rew ω)
  | .or φ ψ => .or (φ.rew ω) (ψ.rew ω)
  | .all φ => .all (φ.rew ω.q)
  | .exs φ => .exs (φ.rew ω.q)

variable {D : Type*} [Tarski.Structure ℒₒᵣ D]
variable (Q : D → D → Prop)

theorem FixedSatSyntax.eval_rew {n m : ℕ} (ω : Rew ℒₒᵣ Empty n Empty m)
    (φ : FixedSatSyntax n) (e : Fin m → D) :
    (φ.rew ω).eval Q e ↔
      φ.eval Q (fun j => (ω (#j)).val e Empty.elim) := by
  induction φ generalizing m with
  | arithmetic φ =>
    have h := Semiformula.eval_rew (s:=inferInstance) (b₂:=e) (f₂:=Empty.elim) ω φ
    simp only [Function.comp_def] at h
    have he : (fun x : Empty => (ω (&x)).val e Empty.elim) =
      (Empty.elim : Empty → D) := Subsingleton.elim _ _
    rw [he] at h
    exact h
  | sat t u =>
    simp only [FixedSatSyntax.rew,FixedSatSyntax.eval,FirstOrder.Semiterm.val_rew]
    have h : FirstOrder.Semiterm.val e Empty.elim ∘ ω ∘ FirstOrder.Semiterm.fvar =
        (Empty.elim : Empty → D) := Subsingleton.elim _ _
    rw [h]
    rfl
  | neg φ ih => exact not_congr (ih ω e)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ ω e) (ihψ ω e)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ ω e) (ihψ ω e)
  | all φ ih =>
    apply forall_congr'
    intro x
    refine (ih ω.q (x :> e)).trans ?_
    have h : (fun j => (ω.q (#j)).val (x :> e) Empty.elim) =
        x :> (fun j => (ω (#j)).val e Empty.elim) := by
      funext j
      cases j using Fin.cases <;> simp
    rw [h]
  | exs φ ih =>
    apply exists_congr
    intro x
    refine (ih ω.q (x :> e)).trans ?_
    have h : (fun j => (ω.q (#j)).val (x :> e) Empty.elim) =
        x :> (fun j => (ω (#j)).val e Empty.elim) := by
      funext j
      cases j using Fin.cases <;> simp
    rw [h]

def FixedSatSyntax.impl {n : ℕ} (φ ψ : FixedSatSyntax n) : FixedSatSyntax n := .or (.neg φ) ψ

theorem FixedSatSyntax.eval_impl {n : ℕ} (φ ψ : FixedSatSyntax n) (e : Fin n → D) :
    (φ.impl ψ).eval Q e ↔ (φ.eval Q e → ψ.eval Q e) := by
  classical
  change (¬ φ.eval Q e ∨ ψ.eval Q e) ↔ _
  tauto

noncomputable def swapFirstTwo (m : ℕ) : Rew ℒₒᵣ Empty (m+1+1) Empty (m+1+1) :=
  Rew.subst (Fin.cases #1 (Fin.cases #0 (fun i => #i.succ.succ)))

noncomputable def FixedSatSyntax.bindParam {m : ℕ} (φ : FixedSatSyntax (m+1+1)) :
    FixedSatSyntax (m+1) := .all (φ.rew (swapFirstTwo m))

theorem FixedSatSyntax.eval_bindParam {m : ℕ} (φ : FixedSatSyntax (m+1+1)) (x : D)
    (v : Fin m → D) :
    φ.bindParam.eval Q (x :> v) ↔ ∀ y, φ.eval Q (x :> y :> v) := by
  change (∀ y : D, (φ.rew (swapFirstTwo m)).eval Q (y :> x :> v)) ↔ _
  apply forall_congr'
  intro y
  rw [FixedSatSyntax.eval_rew Q]
  have h : (fun j => ((swapFirstTwo m) (#j)).val (y :> x :> v) Empty.elim) =
      (x :> y :> v) := by
    funext j
    cases j using Fin.cases
    · simp [swapFirstTwo]
    case succ j =>
      cases j using Fin.cases
      · change ((swapFirstTwo m) (#(Fin.succ (0 : Fin (m+1))))).val (y :> x :> v) Empty.elim = y
        simp only [swapFirstTwo,Rew.subst_bvar,Fin.cases_succ,Fin.cases_zero,
          FirstOrder.Semiterm.val_bvar,Matrix.cons_val_zero]
      · simp [swapFirstTwo]
  rw [h]

noncomputable def FixedSatSyntax.closeParams : {m : ℕ} → FixedSatSyntax (m+1) → FixedSatSyntax 1
  | 0, φ => φ
  | _+1, φ => φ.bindParam.closeParams

theorem FixedSatSyntax.eval_closeParams {m : ℕ} (φ : FixedSatSyntax (m+1)) (x : D) :
    φ.closeParams.eval Q ![x] ↔ ∀ v : Fin m → D, φ.eval Q (x :> v) := by
  induction m with
  | zero =>
    simp [FixedSatSyntax.closeParams]
  | succ m ih =>
    rw [FixedSatSyntax.closeParams,ih]
    simp only [FixedSatSyntax.eval_bindParam]
    constructor
    · intro h v
      have hr := h (Matrix.vecTail v) (v 0)
      rw [show (v 0 :> Matrix.vecTail v) = v from Matrix.cons_head_tail v] at hr
      exact hr
    · intro h v y
      exact h (y :> v)

#print axioms FixedSatSyntax.eval_rew
#print axioms FixedSatSyntax.eval_closeParams
end TruthLib.RigidityArithmeticUpper.SatBlock
