import PropSnd.Arithmetic.Induction

/-! # Replacing finitely many arithmetic parameters by one bound slot -/
namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

private theorem packFinite (m : ℕ) : ∀ {n} (φ : Semiformula ℒₒᵣ (Fin m) n) (v : Fin m → M),
    ∃ p : M, ∃ ψ : Semisentence ℒₒᵣ (n+1), ∀ e : Fin n → M,
      Semiformula.Evalbm M (p :> e) ψ ↔ Semiformula.Eval (standardModel M) e v φ := by
  induction m with
  | zero =>
    intro n φ v
    let ω := Rew.bind (L := ℒₒᵣ) (ξ₂ := Empty)
      (fun i : Fin n => (#i.succ : Semiterm ℒₒᵣ Empty (n+1)))
      (fun i : Fin 0 => i.elim0)
    refine ⟨0, ω ▹ φ, fun e => ?_⟩
    simp [ω, Semiformula.Evalbm, Semiformula.Evalb, Semiformula.eval_rew, Function.comp_def,
      Subsingleton.elim (fun i : Fin 0 => _) v]
  | succ m ih =>
    intro n φ v
    let ω := Rew.bind (L := ℒₒᵣ) (fun i : Fin n => (#i.succ : Semiterm ℒₒᵣ (Fin m) (n+1)))
      (Fin.cases (#0 : Semiterm ℒₒᵣ (Fin m) (n+1)) (fun i => &i))
    obtain ⟨p, ψ, hψ⟩ := ih (ω ▹ φ) (Fin.tail v)
    let terms : Fin ((n+1)+1) → Semiterm ℒₒᵣ Empty (n+3) :=
      #0 :> #1 :> fun i => #i.succ.succ.succ
    let θ : Semisentence ℒₒᵣ (n+1) := ∃' ∃' ((pairDef.val ⇜ ![#2,#0,#1]) ⋏ (ψ ⇜ terms))
    refine ⟨⟪p,v 0⟫, θ, fun e => ?_⟩
    have hterms (x y a : M) :
        (fun i => Semiterm.val (standardModel M) (x :> y :> a :> e) Empty.elim (terms i)) =
          x :> y :> e := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    have hp (a x y : M) :
        Semiformula.Evalbm M (x :> y :> a :> e) (pairDef.val ⇜ ![#2,#0,#1]) ↔ a = ⟪x,y⟫ := by
      simp [Semiformula.Evalbm, Semiformula.Evalb]
    have hv : (fun i : Fin (m+1) =>
        Semiterm.val (standardModel M) (v 0 :> e) (Fin.tail v)
          (Fin.cases (#0 : Semiterm ℒₒᵣ (Fin m) (n+1)) (fun j => &j) i)) = v := by
      funext i; cases i using Fin.cases <;> rfl
    have hω : Semiformula.Eval (standardModel M) (v 0 :> e) (Fin.tail v) (ω ▹ φ) ↔
        Semiformula.Eval (standardModel M) e v φ := by
      simp [ω, Semiformula.eval_rew, Function.comp_def, hv]
    change (∃ y x, Semiformula.Evalbm M (x :> y :> ⟪p,v 0⟫ :> e) (pairDef.val ⇜ ![#2,#0,#1]) ∧
      Semiformula.Evalbm M (x :> y :> ⟪p,v 0⟫ :> e) (ψ ⇜ terms)) ↔ _
    simp only [hp, pair_ext_iff, Semiformula.Evalbm, Semiformula.Evalb, Semiformula.eval_substs, hterms]
    simpa using (hψ (v 0 :> e)).trans hω

/-- Any arithmetic relation definable with parameters admits a single numerical
parameter and a standard parameter-free formula in the extra slot. -/
theorem packParameters {R : (Fin n → M) → Prop} (hR : Language.Definable ℒₒᵣ R) :
    ∃ p : M, ∃ ψ : Semisentence ℒₒᵣ (n+1), ∀ e : Fin n → M,
      Semiformula.Evalbm M (p :> e) ψ ↔ R e := by
  classical
  letI : Inhabited M := ⟨0⟩
  obtain ⟨φ, hφ⟩ := hR.definable
  let f (x : M) : Fin (φ.fvarList.length+1) :=
    ⟨φ.idxOfFVar x, Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩
  obtain ⟨p, ψ, hψ⟩ := packFinite _ (Rew.rewriteMap f ▹ φ) (fun i => φ.enumarateFVar i.val)
  refine ⟨p, ψ, fun e => (hψ e).trans ?_⟩
  rw [Semiformula.eval_rewriteMap]
  have hb := Semiformula.eval_iff_of_funEqOn (s := standardModel M) (e := e) φ
    (ε := fun x => φ.enumarateFVar (f x)) (ε' := id)
    (fun x hx => φ.enumarateFVar_idxOfFVar (Semiformula.mem_fvarList_iff_fvar?.mpr hx))
  exact hb.trans (hφ.iff e)

end PropSnd.Definability
