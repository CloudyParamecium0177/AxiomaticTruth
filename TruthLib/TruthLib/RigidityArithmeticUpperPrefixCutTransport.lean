import TruthLib.RigidityArithmeticUpperCutLanguage

/-! Literal transport along the repository's actual expanded Cut language,
not an arbitrary re-encoding. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem func_old {k f : M} (h : (ℒₒᵣ).IsFunc k f) : L.IsFunc k f := by
  change (“k f. (k = 0 ∧ f = 0) ∨ (k = 0 ∧ f = 1) ∨ (k = 2 ∧ f = 0) ∨ (k = 2 ∧ f = 1)” :
    ArithmeticSemisentence 2).Evalb ![k,f] at h
  simp at h
  simp [Language.IsFunc,Language.isFunc,Language.LORDefinable.func]
  tauto

private theorem rel_old {k r : M} (h : (ℒₒᵣ).IsRel k r) : L.IsRel k r := by
  change (“k r. (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1)” : ArithmeticSemisentence 2).Evalb ![k,r] at h
  simp at h
  simp [Language.IsRel,Language.isRel,Language.LORDefinable.rel]
  tauto

theorem old_uterm {t : M} (h : IsUTerm ℒₒᵣ t) : IsUTerm L t := by
  apply IsUTerm.induction .sigma (L := ℒₒᵣ) ?_ ?_ ?_ ?_ t h
  · definability
  · simp
  · simp
  · intro k f v hk hv ih
    exact IsUTerm.func (func_old hk) ⟨hv.1,ih⟩

theorem old_utermVec {k v : M} (h : IsUTermVec ℒₒᵣ k v) : IsUTermVec L k v :=
  ⟨h.1,fun _ hi => old_uterm (h.nth hi)⟩

theorem old_semiterm {n t : M} (h : IsSemiterm ℒₒᵣ n t) : IsSemiterm L n t := by
  apply IsSemiterm.induction .sigma (L := ℒₒᵣ) ?_ ?_ ?_ ?_ t h
  · definability
  · intro z hz; simpa
  · simp
  · intro k f v hf hv ih
    have hv' : IsSemitermVec L k n v :=
      IsSemitermVec.def.mpr ⟨old_utermVec hv.isUTerm,fun i hi => (ih i hi).bv⟩
    simp [func_old hf,hv']

theorem old_semitermVec {k n v : M} (h : IsSemitermVec ℒₒᵣ k n v) : IsSemitermVec L k n v :=
  IsSemitermVec.def.mpr ⟨old_utermVec h.isUTerm,fun _ hi => (old_semiterm (h.nth hi)).bv⟩

theorem old_semiformula {n p : M} (h : IsSemiformula ℒₒᵣ n p) : IsSemiformula L n p := by
  apply IsSemiformula.pi1_structural_induction (L := ℒₒᵣ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · definability
  · intro n k r v hr hv; simp [rel_old hr,old_semitermVec hv]
  · intro n k r v hr hv; simp [rel_old hr,old_semitermVec hv]
  · simp
  · simp
  · intro n p q _ _ hp hq; simp [hp,hq]
  · intro n p q _ _ hp hq; simp [hp,hq]
  · intro n p _ hp; simp [hp]
  · intro n p _ hp; simp [hp]

theorem old_termBShift {t : M} (h : IsUTerm ℒₒᵣ t) : termBShift L t = termBShift ℒₒᵣ t := by
  apply IsUTerm.induction .sigma (L := ℒₒᵣ) ?_ ?_ ?_ ?_ t h
  · definability
  · simp
  · simp
  · intro k f v hk hv ih
    rw [termBShift_func (func_old hk) (old_utermVec hv),termBShift_func hk hv]
    congr 1
    apply nth_ext' k (len_termBShiftVec (old_utermVec hv)) (len_termBShiftVec hv)
    intro a ha
    rw [nth_termBShiftVec (old_utermVec hv) ha,nth_termBShiftVec hv ha,ih a ha]

theorem old_qVec {w : M} (h : IsUTermVec ℒₒᵣ (len w) w) : qVec L w = qVec ℒₒᵣ w := by
  unfold qVec
  congr 1
  apply nth_ext' (len w) (len_termBShiftVec (old_utermVec h)) (len_termBShiftVec h)
  intro a ha
  rw [nth_termBShiftVec (old_utermVec h) ha,nth_termBShiftVec h ha,old_termBShift (h.nth ha)]

theorem old_termSubst (w : M) {t : M} (h : IsUTerm ℒₒᵣ t) :
    termSubst L w t = termSubst ℒₒᵣ w t := by
  apply IsUTerm.induction .sigma (L := ℒₒᵣ) ?_ ?_ ?_ ?_ t h
  · definability
  · simp
  · simp
  · intro k f v hk hv ih
    rw [termSubst_func (func_old hk) (old_utermVec hv),termSubst_func hk hv]
    congr 1
    apply nth_ext' k (len_termSubstVec (old_utermVec hv)) (len_termSubstVec hv)
    intro a ha
    rw [nth_termSubstVec (old_utermVec hv) ha,nth_termSubstVec hv ha,ih a ha]

theorem old_termSubstVec (w : M) {k v : M} (h : IsUTermVec ℒₒᵣ k v) :
    termSubstVec L k w v = termSubstVec ℒₒᵣ k w v := by
  apply nth_ext' k (len_termSubstVec (old_utermVec h)) (len_termSubstVec h)
  intro a ha
  rw [nth_termSubstVec (old_utermVec h) ha,nth_termSubstVec h ha,old_termSubst _ (h.nth ha)]

theorem old_subst {n p w m : M} (hp : IsSemiformula ℒₒᵣ n p)
    (hw : IsSemitermVec ℒₒᵣ n m w) : subst L w p = subst ℒₒᵣ w p := by
  suffices ∀ m w, IsSemitermVec ℒₒᵣ n m w → subst L w p = subst ℒₒᵣ w p from this m w hw
  apply IsSemiformula.pi1_structural_induction (L := ℒₒᵣ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro n k r v hr hv m w hw
    rw [substs_rel (rel_old hr) (old_utermVec hv.isUTerm),substs_rel hr hv.isUTerm,old_termSubstVec _ hv.isUTerm]
  · intro n k r v hr hv m w hw
    rw [substs_nrel (rel_old hr) (old_utermVec hv.isUTerm),substs_nrel hr hv.isUTerm,old_termSubstVec _ hv.isUTerm]
  · simp
  · simp
  · intro n p q hp hq ihp ihq m w hw
    rw [substs_and (old_semiformula hp).isUFormula (old_semiformula hq).isUFormula,
      substs_and hp.isUFormula hq.isUFormula,ihp _ _ hw,ihq _ _ hw]
  · intro n p q hp hq ihp ihq m w hw
    rw [substs_or (old_semiformula hp).isUFormula (old_semiformula hq).isUFormula,
      substs_or hp.isUFormula hq.isUFormula,ihp _ _ hw,ihq _ _ hw]
  · intro n p hp ih m w hw
    rw [substs_all (old_semiformula hp).isUFormula,substs_all hp.isUFormula,
      old_qVec (hw.lh ▸ hw.isUTerm),ih _ _ hw.qVec]
  · intro n p hp ih m w hw
    rw [substs_ex (old_semiformula hp).isUFormula,substs_ex hp.isUFormula,
      old_qVec (hw.lh ▸ hw.isUTerm),ih _ _ hw.qVec]

end TruthLib.RigidityArithmeticUpper.CutLanguage
