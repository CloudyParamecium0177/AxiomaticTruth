import AlphaCentauri.Bootstrapping.Proof.FvSubst
import AlphaCentauri.Bootstrapping.PartialTruth.Assignment
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.HFS.Basic

/-! # Capture-avoiding replacement of free names by bound terms -/
namespace TruthLib.ModernBindFree
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private noncomputable def blueprint : UformulaRec1.Blueprint :=
  { FvSubst.blueprint ℒₒᵣ with
    allChanges := .mkSigma “out w i. ∃ l, !lenDef l w ∧ !(termBShiftVecGraph ℒₒᵣ) out l w”
    exsChanges := .mkSigma “out w i. ∃ l, !lenDef l w ∧ !(termBShiftVecGraph ℒₒᵣ) out l w” }

private noncomputable def construction : UformulaRec1.Construction M blueprint :=
  { FvSubst.construction ℒₒᵣ with
    allChanges := fun w _ => termBShiftVec ℒₒᵣ (len w) w
    exsChanges := fun w _ => termBShiftVec ℒₒᵣ (len w) w
    allChanges_defined := .mk fun e => by simp [blueprint]
    exChanges_defined := .mk fun e => by simp [blueprint]
    allChanges_monotone := fun _ => le_rfl
    exsChanges_monotone := fun _ => le_rfl }

/-- Bind each free name whose index is in range, lifting the term vector
each time a binder is crossed. Out-of-range names are left untouched. -/
noncomputable def bindFree (w p : M) : M := construction.result ℒₒᵣ w p

noncomputable def bindFreeGraph : 𝚺ᴬ₁.Semisentence 3 := blueprint.result ℒₒᵣ

instance bindFree_defined : 𝚺ᴬ₁-Function₂ (bindFree : M → M → M) via bindFreeGraph :=
  construction.result_defined

instance bindFree_definable : 𝚺ᴬ₁-Function₂ (bindFree : M → M → M) :=
  bindFree_defined.to_definable

@[simp] theorem bindFree_rel {w k r v : M} (hr : (ℒₒᵣ).IsRel k r) (hv : IsUTermVec ℒₒᵣ k v) :
    bindFree w (^rel k r v) = ^rel k r (termFvSubstVec ℒₒᵣ k w v) := by
  simp [bindFree, construction, hr, hv, FvSubst.construction]

@[simp] theorem bindFree_nrel {w k r v : M} (hr : (ℒₒᵣ).IsRel k r) (hv : IsUTermVec ℒₒᵣ k v) :
    bindFree w (^nrel k r v) = ^nrel k r (termFvSubstVec ℒₒᵣ k w v) := by
  simp [bindFree, construction, hr, hv, FvSubst.construction]

@[simp] theorem bindFree_top (w : M) : bindFree w ^⊤ = ^⊤ := by
  simp [bindFree, construction, FvSubst.construction]

@[simp] theorem bindFree_bot (w : M) : bindFree w ^⊥ = ^⊥ := by
  simp [bindFree, construction, FvSubst.construction]

@[simp] theorem bindFree_and {w p q : M} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    bindFree w (p ^⋏ q) = bindFree w p ^⋏ bindFree w q := by
  simp [bindFree, construction, FvSubst.construction, hp, hq]

@[simp] theorem bindFree_or {w p q : M} (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    bindFree w (p ^⋎ q) = bindFree w p ^⋎ bindFree w q := by
  simp [bindFree, construction, FvSubst.construction, hp, hq]

@[simp] theorem bindFree_all {w p : M} (hp : IsUFormula ℒₒᵣ p) :
    bindFree w (^∀ p) = ^∀ (bindFree (termBShiftVec ℒₒᵣ (len w) w) p) := by
  simp [bindFree, construction, FvSubst.construction, hp]

@[simp] theorem bindFree_ex {w p : M} (hp : IsUFormula ℒₒᵣ p) :
    bindFree w (^∃ p) = ^∃ (bindFree (termBShiftVec ℒₒᵣ (len w) w) p) := by
  simp [bindFree, construction, FvSubst.construction, hp]

/-- All pre-existing bound variables and new values are properly scoped
at arbitrary model-internal arities. -/
theorem bindFree_semiformula {n p w : M}
    (hp : IsSemiformula ℒₒᵣ n p) (hw : IsSemitermVec ℒₒᵣ (len w) n w) :
    IsSemiformula ℒₒᵣ n (bindFree w p) := by
  apply IsSemiformula.pi1_structural_induction
    (P := fun n p ↦ ∀ w, IsSemitermVec ℒₒᵣ (len w) n w → IsSemiformula ℒₒᵣ n (bindFree w p))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp w hw
  · definability
  · intro n k R v hr hv w hw
    simp [hr, hv.isUTerm, hw.termFvSubstVec hv]
  · intro n k R v hr hv w hw
    simp [hr, hv.isUTerm, hw.termFvSubstVec hv]
  · simp
  · simp
  · intro n p q hp hq ip iq w hw
    simp [hp.isUFormula, hq.isUFormula, ip w hw, iq w hw]
  · intro n p q hp hq ip iq w hw
    simp [hp.isUFormula, hq.isUFormula, ip w hw, iq w hw]
  · intro n p hp ih w hw
    have hv : IsSemitermVec ℒₒᵣ (len (termBShiftVec ℒₒᵣ (len w) w)) (n+1)
        (termBShiftVec ℒₒᵣ (len w) w) := by simp [hw.isUTerm, hw.termBShiftVec]
    simp [hp.isUFormula, ih _ hv]
  · intro n p hp ih w hw
    have hv : IsSemitermVec ℒₒᵣ (len (termBShiftVec ℒₒᵣ (len w) w)) (n+1)
        (termBShiftVec ℒₒᵣ (len w) w) := by simp [hw.isUTerm, hw.termBShiftVec]
    simp [hp.isUFormula, ih _ hv]

private theorem mem_term_at_vector {k v i x : M} (hv : IsUTermVec ℒₒᵣ k v)
    (hi : i < k) (hx : x ∈ termFreeVariables ℒₒᵣ v.[i]) :
    x ∈ listUnion (termFreeVariablesVec ℒₒᵣ k v) := by
  apply mem_listUnion_iff.mpr
  exact ⟨i, by simpa [hv] using hi, (nth_termFreeVariablesVec hv hi).symm ▸ hx⟩

/-- Arithmetic closing of all free names in a term, preserving its old
bound coordinates; no model-theoretic truth assumptions. -/
private theorem termBind_closed {n w t : M} (ht : IsSemiterm ℒₒᵣ n t)
    (hw : IsSemitermVec ℒₒᵣ (len w) n w)
    (hc : ∀ i < len w, termShift ℒₒᵣ w.[i] = w.[i])
    (hf : ∀ x ∈ termFreeVariables ℒₒᵣ t, x < len w) :
    termShift ℒₒᵣ (termFvSubst ℒₒᵣ w t) = termFvSubst ℒₒᵣ w t := by
  revert hf
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro i hi _; simp
  · intro i h
    have hi := h i (by simp)
    simpa [termFvSubst_fvar, hi] using hc i hi
  · intro k g v hg hv ih h
    have hv' := hw.termFvSubstVec hv
    rw [termFvSubst_func hg hv.isUTerm, termShift_func hg hv'.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hv'.isUTerm]) (by simp [hv.isUTerm])
    intro i hi
    rw [nth_termShiftVec hv'.isUTerm hi, nth_termFvSubstVec hv.isUTerm hi]
    exact ih i hi (fun x hx => h x (by
      rw [termFreeVariables_func hg hv.isUTerm]
      exact mem_term_at_vector hv.isUTerm hi hx))

open Bootstrapping.Arithmetic (numeral) in
private theorem termBind_roundtrip {n m w u e t : M}
    (hnm : n ≤ m) (ht : IsSemiterm ℒₒᵣ n t)
    (hw : IsSemitermVec ℒₒᵣ (len w) m w) (_hu : IsSemitermVec ℒₒᵣ m n u)
    (hb : ∀ i < n, u.[i] = (^#i : M))
    (he : ∀ i < len w, termSubst ℒₒᵣ u w.[i] = numeral e.[i])
    (hf : ∀ x ∈ termFreeVariables ℒₒᵣ t, x < len w) :
    termSubst ℒₒᵣ u (termFvSubst ℒₒᵣ w t) = termFvAssign e t := by
  revert hf
  apply IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · definability
  · intro i hi _
    rw [termFvSubst_bvar, termSubst_bvar, termFvAssign_bvar, hb i hi]
  · intro i h
    have hi := h i (by simp)
    simpa [termFvSubst_fvar, hi] using he i hi
  · intro k g v hg hv ih h
    have hv' := hw.termFvSubstVec (hv.weaken hnm)
    rw [termFvSubst_func hg hv.isUTerm, termSubst_func hg hv'.isUTerm, termFvAssign_func hg hv.isUTerm]
    congr 1
    apply nth_ext' k (by simp [hv'.isUTerm]) (by simp [hv.isUTerm])
    intro i hi
    rw [nth_termSubstVec hv'.isUTerm hi, nth_termFvSubstVec hv.isUTerm hi, nth_termFvAssignVec hv.isUTerm hi]
    exact ih i hi (fun x hx => h x (by
      rw [termFreeVariables_func hg hv.isUTerm]
      exact mem_term_at_vector hv.isUTerm hi hx))

private theorem binderVector_lift {m w : M} (hw : IsSemitermVec ℒₒᵣ (len w) m w) :
    IsSemitermVec ℒₒᵣ (len (termBShiftVec ℒₒᵣ (len w) w)) (m+1)
      (termBShiftVec ℒₒᵣ (len w) w) := by simp [hw.isUTerm, hw.termBShiftVec]

private theorem binderVector_lift_closed {m w : M} (hw : IsSemitermVec ℒₒᵣ (len w) m w)
    (hc : ∀ i < len w, termShift ℒₒᵣ w.[i] = w.[i]) :
    ∀ i < len (termBShiftVec ℒₒᵣ (len w) w),
      termShift ℒₒᵣ (termBShiftVec ℒₒᵣ (len w) w).[i] = (termBShiftVec ℒₒᵣ (len w) w).[i] := by
  intro i hi
  have hi' : i < len w := by simpa [hw.isUTerm] using hi
  rw [nth_termBShiftVec hw.isUTerm hi', ← termBShift_termShift (hw.nth hi'), hc i hi']

private theorem termVector_bind_closed {k n m v w : M} (hnm : n ≤ m) (hv : IsSemitermVec ℒₒᵣ k n v)
    (hw : IsSemitermVec ℒₒᵣ (len w) m w)
    (hc : ∀ i < len w, termShift ℒₒᵣ w.[i] = w.[i])
    (hf : ∀ x ∈ listUnion (termFreeVariablesVec ℒₒᵣ k v), x < len w) :
    termShiftVec ℒₒᵣ k (termFvSubstVec ℒₒᵣ k w v) = termFvSubstVec ℒₒᵣ k w v := by
  have hs := hw.termFvSubstVec (hv.weaken hnm)
  apply nth_ext' k (by simp [hs.isUTerm]) (by simp [hv.isUTerm])
  intro i hi
  rw [nth_termShiftVec hs.isUTerm hi, nth_termFvSubstVec hv.isUTerm hi]
  exact termBind_closed ((hv.weaken hnm).nth hi) hw hc
    (fun x hx => hf x (mem_term_at_vector hv.isUTerm hi hx))

/-- All free names actually in range are removed. Unused original names
do not have to appear in the substitution vector. -/
theorem bindFree_closes {n m w p : M} (hnm : n ≤ m)
    (hp : IsSemiformula ℒₒᵣ n p) (hw : IsSemitermVec ℒₒᵣ (len w) m w)
    (hc : ∀ i < len w, termShift ℒₒᵣ w.[i] = w.[i])
    (hf : ∀ x ∈ freeVariables ℒₒᵣ p, x < len w) :
    (ℒₒᵣ).IsSemisentence m (bindFree w p) := by
  refine .of_shift_eq (bindFree_semiformula (hp.weaken hnm) hw) ?_
  revert m w hnm hw hc hf
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R v hr hv m w hnm hw hc hf
    have hs := hw.termFvSubstVec (hv.weaken hnm)
    rw [bindFree_rel hr hv.isUTerm, shift_rel hr hs.isUTerm, termVector_bind_closed hnm hv hw hc
      (by simpa [freeVariables_rel hr hv.isUTerm] using hf)]
  · intro n k R v hr hv m w hnm hw hc hf
    have hs := hw.termFvSubstVec (hv.weaken hnm)
    rw [bindFree_nrel hr hv.isUTerm, shift_nrel hr hs.isUTerm, termVector_bind_closed hnm hv hw hc
      (by simpa [freeVariables_nrel hr hv.isUTerm] using hf)]
  · simp
  · simp
  · intro n p q hp hq ip iq m w hnm hw hc hf
    rw [bindFree_and hp.isUFormula hq.isUFormula,
      shift_and (bindFree_semiformula (hp.weaken hnm) hw).isUFormula
        (bindFree_semiformula (hq.weaken hnm) hw).isUFormula]
    rw [freeVariables_and hp.isUFormula hq.isUFormula] at hf
    rw [ip hnm hw hc (fun x hx => hf x (by simp [hx])),
      iq hnm hw hc (fun x hx => hf x (by simp [hx]))]
  · intro n p q hp hq ip iq m w hnm hw hc hf
    rw [bindFree_or hp.isUFormula hq.isUFormula,
      shift_or (bindFree_semiformula (hp.weaken hnm) hw).isUFormula
        (bindFree_semiformula (hq.weaken hnm) hw).isUFormula]
    rw [freeVariables_or hp.isUFormula hq.isUFormula] at hf
    rw [ip hnm hw hc (fun x hx => hf x (by simp [hx])),
      iq hnm hw hc (fun x hx => hf x (by simp [hx]))]
  · intro n p hp ih m w hnm hw hc hf
    have hle : n+1 ≤ m+1 := add_le_add_left hnm 1
    have hw' := binderVector_lift hw
    rw [bindFree_all hp.isUFormula, shift_all (bindFree_semiformula (hp.weaken hle) hw').isUFormula,
      ih hle hw' (binderVector_lift_closed hw hc)]
    simpa [freeVariables_all hp.isUFormula, hw.isUTerm] using hf
  · intro n p hp ih m w hnm hw hc hf
    have hle : n+1 ≤ m+1 := add_le_add_left hnm 1
    have hw' := binderVector_lift hw
    rw [bindFree_ex hp.isUFormula, shift_exs (bindFree_semiformula (hp.weaken hle) hw').isUFormula,
      ih hle hw' (binderVector_lift_closed hw hc)]
    simpa [freeVariables_exs hp.isUFormula, hw.isUTerm] using hf

open Bootstrapping.Arithmetic (numeral) in
private theorem bindVector_roundtrip {n m k w u e v : M}
    (hnm : n ≤ m) (hv : IsSemitermVec ℒₒᵣ k n v)
    (hw : IsSemitermVec ℒₒᵣ (len w) m w) (hu : IsSemitermVec ℒₒᵣ m n u)
    (hb : ∀ i < n, u.[i] = (^#i : M))
    (he : ∀ i < len w, termSubst ℒₒᵣ u w.[i] = numeral e.[i])
    (hf : ∀ x ∈ listUnion (termFreeVariablesVec ℒₒᵣ k v), x < len w) :
    termSubstVec ℒₒᵣ k u (termFvSubstVec ℒₒᵣ k w v) = termFvAssignVec k e v := by
  have hfv := hw.termFvSubstVec (hv.weaken hnm)
  apply nth_ext' k (by simp [hfv.isUTerm]) (by simp [hv.isUTerm])
  intro i hi
  rw [nth_termSubstVec hfv.isUTerm hi, nth_termFvSubstVec hv.isUTerm hi, nth_termFvAssignVec hv.isUTerm hi]
  exact termBind_roundtrip hnm (hv.nth hi) hw hu hb he
    (fun x hx => hf x (mem_term_at_vector hv.isUTerm hi hx))

private theorem bind_roundtrip_bound_lift {n m u : M}
    (hnm : n ≤ m) (hu : IsSemitermVec ℒₒᵣ m n u)
    (hb : ∀ i < n, u.[i] = (^#i : M)) :
    ∀ i < n+1, (qVec ℒₒᵣ u).[i] = (^#i : M) := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp [qVec]
  · have hi' : i < n := by simpa using hi
    have hlt : i < m := lt_of_lt_of_le hi' hnm
    rw [nth_qVec_succ hu.isUTerm hlt, hb i hi', termBShift_bvar]

open Bootstrapping.Arithmetic (numeral numeral_bShift) in
private theorem bind_roundtrip_free_lift {n m w u e : M}
    (hw : IsSemitermVec ℒₒᵣ (len w) m w) (hu : IsSemitermVec ℒₒᵣ m n u)
    (he : ∀ i < len w, termSubst ℒₒᵣ u w.[i] = numeral e.[i]) :
    ∀ i < len (termBShiftVec ℒₒᵣ (len w) w),
      termSubst ℒₒᵣ (qVec ℒₒᵣ u) (termBShiftVec ℒₒᵣ (len w) w).[i] = numeral e.[i] := by
  intro i hi
  have hi' : i < len w := by simpa [hw.isUTerm] using hi
  rw [nth_termBShiftVec hw.isUTerm hi', substs_qVec_bShift (hw.nth hi') hu, he i hi', numeral_bShift]

open Bootstrapping.Arithmetic (numeral) in
/-- Simultaneous numeric closure of newly bound slots gives exactly the
original free-variable assignment, without relying on semantic regularity. -/
theorem bindFree_roundtrip {n m w u e p : M}
    (hnm : n ≤ m) (hp : IsSemiformula ℒₒᵣ n p)
    (hw : IsSemitermVec ℒₒᵣ (len w) m w) (hu : IsSemitermVec ℒₒᵣ m n u)
    (hb : ∀ i < n, u.[i] = (^#i : M))
    (he : ∀ i < len w, termSubst ℒₒᵣ u w.[i] = numeral e.[i])
    (hf : ∀ x ∈ freeVariables ℒₒᵣ p, x < len w) :
    subst ℒₒᵣ u (bindFree w p) = fvAssign e p := by
  revert m w u hnm hw hu hb he hf
  apply IsSemiformula.pi1_structural_induction ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k R v hr hv m w u hnm hw hu hb he hf
    have hs := hw.termFvSubstVec (hv.weaken hnm)
    rw [bindFree_rel hr hv.isUTerm, substs_rel hr hs.isUTerm, fvAssign_rel hr hv.isUTerm,
      bindVector_roundtrip hnm hv hw hu hb he (by simpa [freeVariables_rel hr hv.isUTerm] using hf)]
  · intro n k R v hr hv m w u hnm hw hu hb he hf
    have hs := hw.termFvSubstVec (hv.weaken hnm)
    rw [bindFree_nrel hr hv.isUTerm, substs_nrel hr hs.isUTerm, fvAssign_nrel hr hv.isUTerm,
      bindVector_roundtrip hnm hv hw hu hb he (by simpa [freeVariables_nrel hr hv.isUTerm] using hf)]
  · simp
  · simp
  · intro n p q hp hq ip iq m w u hnm hw hu hb he hf
    rw [bindFree_and hp.isUFormula hq.isUFormula,
      substs_and (bindFree_semiformula (hp.weaken hnm) hw).isUFormula
        (bindFree_semiformula (hq.weaken hnm) hw).isUFormula, fvAssign_and hp.isUFormula hq.isUFormula]
    rw [freeVariables_and hp.isUFormula hq.isUFormula] at hf
    rw [ip hnm hw hu hb he (fun x hx => hf x (by simp [hx])),
      iq hnm hw hu hb he (fun x hx => hf x (by simp [hx]))]
  · intro n p q hp hq ip iq m w u hnm hw hu hb he hf
    rw [bindFree_or hp.isUFormula hq.isUFormula,
      substs_or (bindFree_semiformula (hp.weaken hnm) hw).isUFormula
        (bindFree_semiformula (hq.weaken hnm) hw).isUFormula, fvAssign_or hp.isUFormula hq.isUFormula]
    rw [freeVariables_or hp.isUFormula hq.isUFormula] at hf
    rw [ip hnm hw hu hb he (fun x hx => hf x (by simp [hx])),
      iq hnm hw hu hb he (fun x hx => hf x (by simp [hx]))]
  · intro n p hp ih m w u hnm hw hu hb he hf
    have hle : n+1 ≤ m+1 := add_le_add_left hnm 1
    have hw' := binderVector_lift hw
    rw [bindFree_all hp.isUFormula, substs_all (bindFree_semiformula (hp.weaken hle) hw').isUFormula,
      fvAssign_all hp.isUFormula,
      ih hle hw' hu.qVec (bind_roundtrip_bound_lift hnm hu hb) (bind_roundtrip_free_lift hw hu he)]
    simpa [freeVariables_all hp.isUFormula, hw.isUTerm] using hf
  · intro n p hp ih m w u hnm hw hu hb he hf
    have hle : n+1 ≤ m+1 := add_le_add_left hnm 1
    have hw' := binderVector_lift hw
    rw [bindFree_ex hp.isUFormula, substs_ex (bindFree_semiformula (hp.weaken hle) hw').isUFormula,
      fvAssign_exs hp.isUFormula,
      ih hle hw' hu.qVec (bind_roundtrip_bound_lift hnm hu hb) (bind_roundtrip_free_lift hw hu he)]
    simpa [freeVariables_exs hp.isUFormula, hw.isUTerm] using hf

end TruthLib.ModernBindFree
