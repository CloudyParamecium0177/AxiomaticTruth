import PropSnd.Reflection.NamedSemanticSubst
import PropSnd.Reflection.FoundationNamedFormulaSourceSubst
import PropSnd.Reflection.FoundationNamedFormulaFresh
import PropSnd.Reflection.FoundationFormulaFreeOdd
import PropSnd.Reflection.FoundationNNFFull
import PropSnd.Hilbert.PAInductionCodeValidity

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open PropSnd.Hilbert.PAInductionRecognizer
open scoped LO.FirstOrder.Arithmetic
open Code
open private t0 tnext from PropSnd.Hilbert.PAInductionRecognizer
set_option maxHeartbeats 2000000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem zeroSrcLegal : IsSemiterm ℒₒᵣ (0:V) (⌜t0⌝ : V) :=
  (⌜t0⌝ : Bootstrapping.Semiterm V ℒₒᵣ 0).isSemiterm

private theorem nextSrcLegal : IsSemiterm ℒₒᵣ (1:V) (⌜tnext⌝ : V) := by
  change IsSemiterm ℒₒᵣ (1:V) (⌜tnext⌝ : Bootstrapping.Semiterm V ℒₒᵣ 1).val
  simpa only [Nat.cast_one] using (⌜tnext⌝ : Bootstrapping.Semiterm V ℒₒᵣ 1).isSemiterm

private theorem decode_src_zero (d : V) : foundationEnvTerm d (⌜t0⌝ : V) = 0 := by
  have h : (⌜t0⌝ : V) = ^func 0 (zeroIndex : V) 0 := by rfl
  rw [h, foundationEnvTerm_arity LOR_func_zeroIndex (by simp)]
  simp [coe_zeroIndex_eq]

private theorem one_src_eq :
    (⌜((1:ℕ) : SyntacticSemiterm ℒₒᵣ 1)⌝ : V) = ^func 0 (oneIndex : V) 0 := by
  change (⌜((1:ℕ) : SyntacticSemiterm ℒₒᵣ 1)⌝ : Bootstrapping.Semiterm V ℒₒᵣ 1).val = _
  rw [LO.FirstOrder.Semiterm.typed_quote_numeral_eq_numeral_one (V := V) (n := 1)]
  change numeral (1:V) = _
  simp [numeral, Arithmetic.one, qqFunc_absolute, qqFuncN_eq_qqFunc]

private theorem decode_src_next (d : V) :
    foundationEnvTerm d (⌜tnext⌝ : V) = Code.add d.[0] (Code.succ 0) := by
  have h : (⌜tnext⌝ : V) = (^#(0:V)) ^+ (^func 0 (oneIndex : V) 0) := by
    unfold tnext
    rw [LO.FirstOrder.Semiterm.quote_def (L := ℒₒᵣ), LO.FirstOrder.Semiterm.typed_quote_add]
    change (⌜(#(0:Fin 1) : SyntacticSemiterm ℒₒᵣ 1)⌝ : V) ^+
      (⌜((1:ℕ) : SyntacticSemiterm ℒₒᵣ 1)⌝ : V) = _
    rw [LO.FirstOrder.Semiterm.quote_bvar (L := ℒₒᵣ), one_src_eq]
    simp
  rw [h, qqAdd, foundationEnvTerm_arity LOR_func_addIndex (by simp)]
  have h1 : foundationEnvTerm d (^func 0 (1:V) 0) = Code.succ 0 := by
    have hone : (ℒₒᵣ).IsFunc 0 (1:V) := (coe_oneIndex_eq (V := V)) ▸ LOR_func_oneIndex
    rw [foundationEnvTerm_arity hone (by simp)]
    simp [Code.succ]
  simp [coe_addIndex_eq, coe_oneIndex_eq, h1]

private theorem safe_final_term {q w n b : V} (hq : IsSemiformula ℒₒᵣ (n+1) q)
    (hb : formulaComplexity ℒₒᵣ q*4 < b) :
    NoBinder b (foundationEnvFormula (foundationEnvPush w) q) :=
  foundationEnvFormula_noBinder q (n+1) _ b hq hb

/-- Θ induces actual internal induction over the value of one distinguished
variable, with every other assignment fixed. -/
theorem dx_var_induction {T : V → Prop} (ind : ThetaInduction T) (f e v : V)
    (base : Dx (Dof T) f (concat e ⟪v,0⟫))
    (step : ∀ a, Dx (Dof T) f (concat e ⟪v,a⟫) →
      Dx (Dof T) f (concat e ⟪v,a+1⟫)) :
    ∀ a, Dx (Dof T) f (concat e ⟪v,a⟫) := by
  let row (a : V) := close f (Witness.restr (concat e ⟪v,a⟫) (fvl f))
  haveI : Language.DefinableFunction₁ ℒₒᵣ row := by unfold row; arith_def
  have rd (a : V) : T (row a) ↔ Dx (Dof T) f (concat e ⟪v,a⟫) := by
    simp [row, Dx, Dof, legal_restr]
  intro a
  apply (rd a).mp
  apply definable_truth_trace ind row (a+1) _ a (by simp)
  intro i _ ih
  by_cases hi : i = 0
  · subst i
    exact (rd _).mpr base
  · obtain ⟨j,rfl⟩ := (zero_or_succ i).resolve_left hi
    exact (rd _).mpr (step j ((rd j).mp (ih j (by simp))))


/-- Exact local semantic substitution interface; no identifications of
co-denoting syntax or regularity axioms are included. -/
def IndBodySubstitution (T : V → Prop) : Prop :=
  ∀ x r p e : V, (∀ y, OccT y r → NoBinder y p) →
    (Dx (Dof T) (replace x r p) e ↔
      Dx (Dof T) p (concat e ⟪x,tvalE e r⟫))

private theorem tempStable_var {b x r : V} (hb : b % 4 = 0) (hx : x % 4 = 2) :
    replaceTerm x r (variableTerm b) = variableTerm b := by
  have hne : b ≠ x := by intro e; rw [e,hx] at hb; simp at hb
  simp [hne]

private theorem stable_nil : FinalBoundEnv (0:V) 0 := by
  intro i hi; simp at hi

private theorem stable_var {b : V} (hb : b % 4 = 0) : FinalBoundEnv (1:V) (variableTerm b ∷ 0) := by
  intro i hi x r hx
  rw [lt_one_iff_eq_zero.mp hi]
  simpa using (tempStable_var (r := r) hb hx)

private theorem slot_value {T : V → Prop} (transp : IndBodySubstitution T)
    {p r e : V} (hp : IsSemiformula ℒₒᵣ 1 p)
    (hr : ∀ x t, x % 4 = 2 → replaceTerm x t r = r)
    (hs : ∀ y, OccT y r → NoBinder y (foundationEnvFormula (foundationEnvPush 0) p)) :
    Dx (Dof T) (foundationEnvFormula (r ∷ 0) p) e ↔
      Dx (Dof T) (foundationEnvFormula (foundationEnvPush 0) p)
        (concat e ⟪foundationEnvTemp 0,tvalE e r⟫) := by
  rw [foundationEnvFormula_push_replace_tempStable (n := 0) (w := 0) (by simpa using hp) (by simp) (fun x hx t => hr x t hx)
    (by intro i hi; simp at hi)]
  exact transp _ _ _ _ hs

private theorem slot_zero {T : V → Prop} (transp : IndBodySubstitution T)
    {p e : V} (hp : IsSemiformula ℒₒᵣ 1 p) :
    Dx (Dof T) (foundationEnvFormula 0 (substs1 ℒₒᵣ ⌜t0⌝ p)) e ↔
      Dx (Dof T) (foundationEnvFormula (foundationEnvPush 0) p)
        (concat e ⟪foundationEnvTemp 0,0⟫) := by
  have h := foundationEnvFormula_sourceSubsts1 hp zeroSrcLegal (by simp) stable_nil
    (by intro x r _; rw [decode_src_zero]; simp)
  rw [h, decode_src_zero]
  simpa using slot_value (e := e) transp hp (r := 0) (by intro; simp)
    (by intro y h; simp [OccT] at h)

private theorem slot_var {T : V → Prop} (transp : IndBodySubstitution T)
    {p b e : V} (hp : IsSemiformula ℒₒᵣ 1 p) (hm : b % 4 = 0)
    (hb : formulaComplexity ℒₒᵣ p*4 < b) :
    Dx (Dof T) (foundationEnvFormula (variableTerm b ∷ 0) p) e ↔
      Dx (Dof T) (foundationEnvFormula (foundationEnvPush 0) p)
        (concat e ⟪foundationEnvTemp 0,lookupE e b⟫) := by
  have hs : ∀ y, OccT y (variableTerm b) → NoBinder y (foundationEnvFormula (foundationEnvPush 0) p) := by
    intro y hy
    have e : b = y := by
      by_contra hn
      exact hy (by simp [hn])
    subst y
    exact safe_final_term (by simpa using hp : IsSemiformula ℒₒᵣ ((0:V)+1) p) hb
  simpa using slot_value (e := e) transp hp (r := variableTerm b)
    (fun _ _ => tempStable_var hm) hs

private theorem slot_next {T : V → Prop} (transp : IndBodySubstitution T)
    {p b e : V} (hp : IsSemiformula ℒₒᵣ 1 p) (hm : b % 4 = 0)
    (hb : formulaComplexity ℒₒᵣ p*4 < b) :
    Dx (Dof T) (foundationEnvFormula (variableTerm b ∷ 0) (substs1 ℒₒᵣ ⌜tnext⌝ p)) e ↔
      Dx (Dof T) (foundationEnvFormula (foundationEnvPush 0) p)
        (concat e ⟪foundationEnvTemp 0,lookupE e b+1⟫) := by
  let r := Code.add (variableTerm b) (Code.succ 0)
  have ht : foundationEnvTerm (variableTerm b ∷ 0) (⌜tnext⌝ : V) = r := by
    simp [decode_src_next, r]
  have hst : ∀ x s, x % 4 = 2 → replaceTerm x s r = r := by
    intro x s hx
    simp [r, tempStable_var hm hx]
  rw [foundationEnvFormula_sourceSubsts1 hp nextSrcLegal (by simp) (stable_var hm)
    (fun x s hx => by rw [ht]; exact hst x s hx), ht]
  have hs : ∀ y, OccT y r → NoBinder y (foundationEnvFormula (foundationEnvPush 0) p) := by
    intro y hy
    have h : b = y := by
      by_contra hn
      exact hy (by simp [r,hn])
    subst y
    exact safe_final_term (by simpa using hp : IsSemiformula ℒₒᵣ ((0:V)+1) p) hb
  simpa [r] using slot_value (e := e) transp hp hst hs

open private subFormulaTest from PropSnd.Arithmetic.Legality in
private theorem dx_slot_drop_bound {T : V → Prop} {p e b x : V}
    (hp : IsSemiformula ℒₒᵣ 1 p) (hm : b % 4 = 0) (a : V) :
    Dx (Dof T) (foundationEnvFormula (foundationEnvPush 0) p)
        (concat (concat e ⟪b,x⟫) ⟪foundationEnvTemp 0,a⟫) ↔
      Dx (Dof T) (foundationEnvFormula (foundationEnvPush 0) p)
        (concat e ⟪foundationEnvTemp 0,a⟫) := by
  apply Dx_congr
  intro y hy
  have hbodd (i : V) : b ≠ i*2+1 := by
    intro h
    have hm' : b % 2 = 0 := by
      have hdiv : (2:V) ∣ 4 := ⟨2, by exact_mod_cast (by decide : (4:ℕ) = 2*2)⟩
      exact mod_eq_zero_iff_dvd.mpr (dvd_trans hdiv (mod_eq_zero_iff_dvd.mp hm))
    rw [h,mod_mul_add_of_lt _ 2 (by simp)] at hm'
    simp at hm'
  have hbt : foundationEnvTemp (0:V) ≠ b := by
    intro h; have hm' := foundationEnvTemp_mod (0:V)
    rw [h,hm] at hm'; simp at hm'
  have hf := foundationEnvFormula_nonfree p hp.isUFormula (foundationEnvPush 0) b hbodd (by
    intro i
    by_cases hi : i < len (foundationEnvPush (0:V))
    · have hi0 : i = 0 := lt_one_iff_eq_zero.mp (by simpa [foundationEnvPush] using hi)
      subst i
      simp [foundationEnvPush,hbt]
    · rw [nth_lt_len (le_of_not_gt hi)]
      simp)
  have hn : b ≠ y := by
    intro h; subst y; exact ((freeIn_iff_zero _ _).mp hy) hf
  by_cases he : foundationEnvTemp (0:V) = y <;> simp [lookupE_concat, he, hn]

/-- Quantifier readout in the final binder environment required by the
actual Foundation implication decoder. -/
private theorem dx_foundation_oneAll {D : V → V → Prop} (cs : CSClauses D) {q e : V}
    (hq : IsSemiformula ℒₒᵣ 1 q) :
    Dx D (foundationEnvFormula 0 (^∀ q)) e ↔
      ∀ a, Dx D (foundationEnvFormula (variableTerm (foundationEnvBinder q) ∷ 0) q)
        (concat e ⟪foundationEnvBinder q,a⟫) := by
  rw [foundationEnvFormula_all _ hq.isUFormula,
    foundationEnvFormula_rename_final (n := 0) (w := 0) (by simpa using hq) (by simp)
      (by intro i hi; simp at hi), Dx_allQ cs]


private theorem binder_above_matrix (q : V) :
    formulaComplexity ℒₒᵣ q * 4 < foundationEnvBinder q := by
  unfold foundationEnvBinder
  rw [add_mul, one_mul]
  exact lt_add_of_pos_right _ (by simp)

private theorem imp_binder_above {p q : V} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    formulaComplexity ℒₒᵣ p * 4 < foundationEnvBinder (Bootstrapping.imp ℒₒᵣ p q) := by
  apply lt_of_le_of_lt _ (binder_above_matrix (Bootstrapping.imp ℒₒᵣ p q))
  unfold Bootstrapping.imp
  rw [formulaComplexity_or hp.neg hq, formulaComplexity_neg hp]
  exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans le_self_add) (by simp)

/-- Truth of the actual Foundation recognizer's induction body. The only
transport input is the exact capture-safe old substitution lemma. -/
theorem foundationIndBody_of_substitution {T : V → Prop} (cl : Clauses T)
    (ind : ThetaInduction T) (transp : IndBodySubstitution T)
    {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) (e : V) :
    Dx (Dof T) (foundationEnvFormula 0 (indBody p)) e := by
  let z := substs1 ℒₒᵣ (⌜t0⌝ : V) p
  let s := substs1 ℒₒᵣ (⌜tnext⌝ : V) p
  let q := Bootstrapping.imp ℒₒᵣ p s
  have hz : IsSemiformula ℒₒᵣ 0 z := IsSemiformula.substs1 zeroSrcLegal hp
  have hs : IsSemiformula ℒₒᵣ 1 s := IsSemiformula.substs1 nextSrcLegal hp
  have hq : IsSemiformula ℒₒᵣ 1 q := (IsSemiformula.imp (L := ℒₒᵣ)).mpr ⟨hp,hs⟩
  have hqa : IsSemiformula ℒₒᵣ 0 (^∀ q) := (IsSemiformula.all (L := ℒₒᵣ)).mpr (by simpa using hq)
  have hpa : IsSemiformula ℒₒᵣ 0 (^∀ p) := (IsSemiformula.all (L := ℒₒᵣ)).mpr (by simpa using hp)
  have cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  change Dx (Dof T) (foundationEnvFormula 0
    (Bootstrapping.imp ℒₒᵣ z (Bootstrapping.imp ℒₒᵣ (^∀ q) (^∀ p)))) e
  apply (foundationImp_semantic cl ind hz ((IsSemiformula.imp (L := ℒₒᵣ)).mpr ⟨hqa,hpa⟩) e).mpr
  intro base
  apply (foundationImp_semantic cl ind hqa hpa e).mpr
  intro step
  have base' := (slot_zero (e := e) transp hp).mp base
  have step' := (dx_foundation_oneAll cs hq).mp step
  let b := foundationEnvBinder q
  have hm : b % 4 = 0 := foundationEnvBinder_mod q
  have hB : formulaComplexity ℒₒᵣ p*4 < b := imp_binder_above hp.isUFormula hs.isUFormula
  have hf : FinalNamedSlots (variableTerm b ∷ (0:V)) :=
    finalNamedSlots_push (w := (0:V)) (by intro i hi; simp at hi) hm
  have each (a : V) :
      Dx (Dof T) (foundationEnvFormula (foundationEnvPush 0) p)
        (concat e ⟪foundationEnvTemp 0,a⟫) →
      Dx (Dof T) (foundationEnvFormula (foundationEnvPush 0) p)
        (concat e ⟪foundationEnvTemp 0,a+1⟫) := by
    let ea := concat e ⟪b,a⟫
    have read (u : V) :
        Dx (Dof T) (foundationEnvFormula (foundationEnvPush 0) p)
            (concat ea ⟪foundationEnvTemp 0,u⟫) ↔
          Dx (Dof T) (foundationEnvFormula (foundationEnvPush 0) p)
            (concat e ⟪foundationEnvTemp 0,u⟫) :=
      dx_slot_drop_bound hp hm u
    have loc := (foundationImp_semantic_env cl ind
      (p := p) (q := s) (w := variableTerm b ∷ (0:V)) (by simpa using hp) (by simpa using hs) hf ea).mp (step' a)
    have la : lookupE ea b = a := by simp [ea,lookupE_concat]
    intro ih
    have hsrc := (slot_var (e := ea) transp hp hm hB).mpr (la.symm ▸ (read a).mpr ih)
    have hdst := (slot_next (e := ea) transp hp hm hB).mp (loc hsrc)
    exact (read (a+1)).mp (la ▸ hdst)
  have all := dx_var_induction ind _ e (foundationEnvTemp 0) base' each
  apply (dx_foundation_oneAll cs hp).mpr
  intro a
  let c := foundationEnvBinder p
  let ea := concat e ⟪c,a⟫
  have la : lookupE ea c = a := by simp [ea,lookupE_concat]
  apply (slot_var (e := ea) transp hp (foundationEnvBinder_mod p) (binder_above_matrix p)).mpr
  rw [la]
  exact (dx_slot_drop_bound hp (foundationEnvBinder_mod p) a).mpr (all a)


/-- The actual Foundation induction body is true in the original numeral
CT₀ model; no REG or extra semantic law is assumed. -/
theorem foundationIndBody_truth {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p : V} (hp : IsSemiformula ℒₒᵣ 1 p) (e : V) :
    Dx (Dof T) (foundationEnvFormula 0 (indBody p)) e :=
  foundationIndBody_of_substitution cl ind
    (fun x r p u h => dx_captureSafe_subst cl ind (p := p) (r := r) h x u) hp e

end PropSnd.Reflection
