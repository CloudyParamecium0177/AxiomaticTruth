import PropSnd.Reflection.NamedNativeTruthAtoms
import PropSnd.Reflection.FoundationTermInstance
import PropSnd.Reflection.FoundationNamedFormulaSourceSubst
import PropSnd.Reflection.FoundationFormulaFreeOdd
import PropSnd.Reflection.NamedSemanticSubst

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 1500000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem odd_open_eq {p y : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    foundationEnvFormula 0 (substs1 ℒₒᵣ (^&y) p) =
      Code.replace (foundationEnvTemp (0:V)) (Code.variableTerm (y*2+1))
        (foundationEnvFormula (foundationEnvPush (0:V)) p) := by
  have hs (x : V) (hx : x % 4 = 2) (r : V) :
      Code.replaceTerm x r (Code.variableTerm (y*2+1)) = Code.variableTerm (y*2+1) := by
    simp [Ne.symm (evenName_ne_odd hx y)]
  rw [foundationEnvFormula_sourceSubsts1 hp (by simp : IsSemiterm ℒₒᵣ 0 (^&y)) (by simp)
    (by simp [FinalBoundEnv]) (by intro x r h; simpa using hs x h r),foundationEnvTerm_fvar]
  exact foundationEnvFormula_push_replace_tempStable (n:=0) (by simpa using hp) (by simp)
    (fun x hx r => hs x hx r) (by simp)

private theorem safe_word {r p : V} (h : NoBinder r p) :
    SubstSafe (Code.variableTerm r) p := by
  intro x hx
  have he : x = r := by
    by_contra hn
    apply hx
    simp [Ne.symm hn]
  simpa [he] using h

private theorem updated_same {D : V → V → Prop} {p e x y z a : V}
    (hx : Code.replace x 0 p = p) (hy : Code.replace y 0 p = p) :
    Dx D p (concat (concat e ⟪x,a⟫) ⟪z,a⟫) ↔
      Dx D p (concat (concat e ⟪y,a⟫) ⟪z,a⟫) := by
  apply Dx_congr D
  intro w hw
  have hn₁ : x ≠ w := by
    intro h; subst w
    exact ((freeIn_iff_zero _ _).mp hw) hx
  have hn₂ : y ≠ w := by
    intro h; subst w
    exact ((freeIn_iff_zero _ _).mp hw) hy
  rw [lookupE_concat,lookupE_concat]
  simp [lookupE_concat,hn₁,hn₂]

private theorem opened_body_same {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p y e : V} (hp : IsSemiformula ℒₒᵣ 1 p)
    (hy : formulaComplexity ℒₒᵣ p * 4 < y*2+1)
    (hFresh : Code.replace (y*2+1) 0 (foundationEnvFormula (foundationEnvPush (0:V)) p) =
      foundationEnvFormula (foundationEnvPush (0:V)) p) (a : V) :
    Dx (Dof T) (foundationEnvRename 0 p (foundationEnvFormula (foundationEnvPush (0:V)) p))
      (concat e ⟪foundationEnvBinder p,a⟫) ↔
    Dx (Dof T) (foundationEnvFormula 0 (substs1 ℒₒᵣ (^&y) p))
      (concat e ⟪y*2+1,a⟫) := by
  let b := foundationEnvBinder p
  let c := foundationEnvFormula (foundationEnvPush (0:V)) p
  have hb : formulaComplexity ℒₒᵣ p*4 < b := by
    unfold b foundationEnvBinder
    rw [add_mul,one_mul]
    exact lt_add_of_pos_right _ (by simp)
  have hB := safe_word (foundationEnvFormula_noBinder p 1 (foundationEnvPush 0) b hp hb)
  have hY := safe_word (foundationEnvFormula_noBinder p 1 (foundationEnvPush 0) (y*2+1) hp hy)
  have hFreshB : Code.replace b 0 c = c := by
    apply foundationEnvFormula_fresh p 1 _ _ hp hb (foundationEnvBinder_mod p)
      (oddName_ne_mult4 (foundationEnvBinder_mod p))
    intro i hi
    rw [lt_one_iff_eq_zero.mp hi]
    have hh : b ≠ foundationEnvTemp (0:V) := by
      intro eq
      have hmod := foundationEnvBinder_mod p
      change b % 4 = 0 at hmod
      rw [eq,foundationEnvTemp_mod] at hmod
      exact (by simp : (2:V) ≠ 0) hmod
    simp [foundationEnvPush,Ne.symm hh]
  rw [odd_open_eq hp]
  unfold foundationEnvRename
  change Dx (Dof T) (Code.replace (foundationEnvTemp 0) (Code.variableTerm b) c) _ ↔
    Dx (Dof T) (Code.replace (foundationEnvTemp 0) (Code.variableTerm (y*2+1)) c) _
  let t := foundationEnvTemp (0:V)
  let Y := y*2+1
  have hL := dx_captureSafe_subst cl ind (p:=c) (r:=Code.variableTerm b) hB t (concat e ⟪b,a⟫)
  have hR := dx_captureSafe_subst cl ind (p:=c) (r:=Code.variableTerm Y) hY t (concat e ⟪Y,a⟫)
  have hxB : tvalE (concat e ⟪b,a⟫) (Code.variableTerm b) = a := by
    rw [tvalE_var,lookupE_concat,if_pos rfl]
  have hxY : tvalE (concat e ⟪Y,a⟫) (Code.variableTerm Y) = a := by
    rw [tvalE_var,lookupE_concat,if_pos rfl]
  rw [hxB] at hL
  rw [hxY] at hR
  exact hL.trans ((updated_same (D:=Dof T) (e:=e) (z:=t) (a:=a) hFreshB hFresh).trans hR.symm)

/-- Opening a native universal at a fresh free name, with that name varied
in the coded assignment rather than by unbounded numeral syntax. -/
theorem named_native_all_open {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p y e : V} (hp : IsSemiformula ℒₒᵣ 1 p)
    (hy : formulaComplexity ℒₒᵣ p * 4 < y*2+1)
    (hFresh : Code.replace (y*2+1) 0 (foundationEnvFormula (foundationEnvPush (0:V)) p) =
      foundationEnvFormula (foundationEnvPush (0:V)) p) :
    Dx (Dof T) (foundationEnvFormula 0 (^∀ p)) e ↔ ∀ a,
      Dx (Dof T) (foundationEnvFormula 0 (substs1 ℒₒᵣ (^&y) p)) (concat e ⟪y*2+1,a⟫) := by
  rw [foundationEnvFormula_all _ hp.isUFormula, Dx_allQ (Dof_clauses ((wclauses_num_iff T).mpr cl))]
  exact forall_congr' (opened_body_same cl ind hp hy hFresh)

theorem named_native_ex_open {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p y e : V} (hp : IsSemiformula ℒₒᵣ 1 p)
    (hy : formulaComplexity ℒₒᵣ p * 4 < y*2+1)
    (hFresh : Code.replace (y*2+1) 0 (foundationEnvFormula (foundationEnvPush (0:V)) p) =
      foundationEnvFormula (foundationEnvPush (0:V)) p) :
    Dx (Dof T) (foundationEnvFormula 0 (^∃ p)) e ↔ ∃ a,
      Dx (Dof T) (foundationEnvFormula 0 (substs1 ℒₒᵣ (^&y) p)) (concat e ⟪y*2+1,a⟫) := by
  rw [foundationEnvFormula_ex _ hp.isUFormula, Dx_exQ (Dof_clauses ((wclauses_num_iff T).mpr cl))]
  exact exists_congr (opened_body_same cl ind hp hy hFresh)

end PropSnd.Reflection
