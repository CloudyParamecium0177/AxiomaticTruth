import PropSnd.Reflection.NamedNativeTruthChartLookup

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
open OldKernel (namedFold namedFold_truth namedFold_scope)
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1000000

private instance guideRows_def (μ : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ] (y : V) :
    Language.DefinableFunction₁ ℒₒᵣ (fun i => Code.neg (guideRead (μ i) y i)) := by arith_def

private noncomputable def guideRows (μ : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ] (n y : V) :=
  definableTable (fun i => Code.neg (guideRead (μ i) y i)) n

private instance guideRows_graph (μ : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ] :
    Language.DefinableFunction₂ ℒₒᵣ (guideRows μ) := by
  have d : Language.DefinableRel₃ ℒₒᵣ
      (fun s n y : V => len s = n ∧ ∀ i < n, nth s i = Code.neg (guideRead (μ i) y i)) := by arith_def
  apply d.of_iff
  intro v
  exact definableTable_eq_iff (fun i => Code.neg (guideRead (μ i) (v 2) i)) (v 1) (v 0)

noncomputable def guideGuard (μ : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ] (n y : V) : V :=
  Code.neg (namedFold (guideRows μ n y) n)

instance guideGuard_def (μ : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ] :
    Language.DefinableFunction₂ ℒₒᵣ (guideGuard μ) := by
  unfold guideGuard namedFold
  arith_def

theorem guideGuard_eval {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (μ : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ] (n y e : V) (hy : 5 < y) :
    Dx (Dof T) (guideGuard μ n y) e ↔ ∀ i < n, lookupE e (μ i) = lookupE (lookupE e y) i := by
  let cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  rw [guideGuard,Dx_neg cs,namedFold_truth cl (exactDisjunctionH cl (propRefH_of_induction cl ind).sndH) ind]
  have h (i : V) (hi : i<n) : Dx (Dof T) (nth (guideRows μ n y) i) e ↔
      ¬ lookupE e (μ i) = lookupE (lookupE e y) i := by
    rw [guideRows,definableTable_entry _ hi,Dx_neg cs,guideRead_eval cs hy]
  constructor
  · intro H i hi
    by_contra hn
    exact H ⟨i,hi,(h i hi).mpr hn⟩
  · rintro H ⟨i,hi,hn⟩
    exact (h i hi).mp hn (H i hi)

theorem guideGuard_scope (μ : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ]
    {n y g x : V} (hg : 6 ≤ g) (hm : ∀ i < n, μ i < g) (hx : g ≤ x) (hxy : x ≠ y) (r : V) :
    Code.replace x r (guideGuard μ n y) = guideGuard μ n y := by
  have hLen : len (guideRows μ n y) = n := by rw [guideRows,definableTable_len]
  have hRows : ∀ i < len (guideRows μ n y), 
      Code.replace x r (nth (guideRows μ n y) i) = nth (guideRows μ n y) i := by
    intro i hi
    rw [hLen] at hi
    rw [guideRows,definableTable_entry _ hi,Code.sub_neg,
      guideRead_scope (hg.trans hx) ((hm i hi).trans_le hx).ne
        (fun he => hxy he.symm) i r]
  have hf : ∀ k ≤ n, Code.replace x r (namedFold (guideRows μ n y) k) =
      namedFold (guideRows μ n y) k := by
    apply paInd
    · unfold namedFold
      arith_def
    · simp [OldKernel.namedFold_zero,zeroEq]
    · intro k ih hk
      have hk' : k < n := lt_iff_succ_le.mpr hk
      rw [OldKernel.namedFold_succ,sub_or,ih hk'.le,hRows k (hLen.symm ▸ hk')]
  rw [guideGuard,Code.sub_neg,hf n le_rfl]

noncomputable def guidedBranch (μ : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ] (n y g q : V) : V :=
  oldBoundClosure g (Code.imp (guideGuard μ n y) q)

instance guidedBranch_def (μ : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ] :
    Language.DefinableFunction₄ ℒₒᵣ (guidedBranch μ) := by
  unfold guidedBranch
  arith_def

open private subFormulaTest from PropSnd.Arithmetic.Legality
/-- Evaluates one branch using its own quantified low-name slots, and the
shared guide-coded valuation. The left inverse supplies an actual coded
compatible assignment, not just uniqueness of its values. -/
theorem guidedBranch_eval {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (μ ν : V → V) [Language.DefinableFunction₁ ℒₒᵣ μ] [Language.DefinableFunction₁ ℒₒᵣ ν]
    {n y g q : V} (hg : 6 ≤ g) (hy : g < y)
    (hm : ∀ i < n, μ i < g) (hν : ∀ i < n, ν (μ i) = i)
    (hq : ∀ x, FreeIn x q → ∃ i < n, μ i = x) {d e : V}
    (hd : ∀ i < n, lookupE d (μ i) = lookupE (lookupE e y) i) :
    Dx (Dof T) (guidedBranch μ n y g q) e ↔ Dx (Dof T) q d := by
  let cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  have h56 : (5:V) < 6 := by exact_mod_cast (by decide : (5:ℕ)<6)
  have h5 : (5:V) < y := h56.trans (hg.trans_lt hy)
  have hp : ∀ x r, g ≤ x → x ≠ y →
      Code.replace x r (Code.imp (guideGuard μ n y) q) = Code.imp (guideGuard μ n y) q := by
    intro x r hx hxy
    rw [sub_imp,guideGuard_scope μ hg hm hx hxy]
    congr 1
    apply subFormulaTest _ _ _
    apply Or.inl
    by_contra hf
    obtain ⟨i,hi,hix⟩ := hq x ((freeIn_iff_zero _ _).mpr hf)
    exact (not_lt_of_ge hx) (hix ▸ hm i hi)
  rw [guidedBranch,oldBoundClosure_openGuide cl ind hy hp]
  have atGuide (w : V) : lookupE (concat (namedEnv g w) ⟪y,lookupE e y⟫) y = lookupE e y := by
    rw [lookupE_concat,if_pos rfl]
  have atSlot (w i : V) (hi : i<n) :
      lookupE (concat (namedEnv g w) ⟪y,lookupE e y⟫) (μ i) = nth w (μ i) := by
    rw [lookupE_concat,if_neg ((hm i hi).trans hy).ne.symm,namedEnv_lookup_lt (hm i hi)]
  have eval (w : V) :
      Dx (Dof T) (Code.imp (guideGuard μ n y) q) (concat (namedEnv g w) ⟪y,lookupE e y⟫) ↔
        ((∀ i < n, nth w (μ i) = lookupE (lookupE e y) i) →
          Dx (Dof T) q (concat (namedEnv g w) ⟪y,lookupE e y⟫)) := by
    rw [Dx_imp cs,guideGuard_eval cl ind μ n y _ h5,atGuide]
    apply imp_congr _ Iff.rfl
    exact forall_congr' (fun i => imp_congr_right (fun hi => by rw [atSlot w i hi]))
  have same (w : V) (hw : ∀ i < n, nth w (μ i) = lookupE (lookupE e y) i) :
      Dx (Dof T) q (concat (namedEnv g w) ⟪y,lookupE e y⟫) ↔ Dx (Dof T) q d := by
    apply Dx_congr (Dof T)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := hq x hx
    exact (atSlot w i hi).trans ((hw i hi).trans (hd i hi).symm)
  constructor
  · intro H
    let a := lookupE e y
    haveI : Language.DefinableFunction₁ ℒₒᵣ (fun i => lookupE a (ν i)) := by arith_def
    obtain ⟨w,hl,hW⟩ := definable_rows (fun i => lookupE a (ν i)) g
    have hSat (i : V) (hi : i < n) : nth w (μ i) = lookupE (lookupE e y) i := by
      rw [hW _ (hm i hi),hν i hi]
    exact (same w hSat).mp ((eval w).mp (H w hl) hSat)
  · intro H w _
    exact (eval w).mpr (fun h => (same w h).mpr H)

end PropSnd.Reflection
