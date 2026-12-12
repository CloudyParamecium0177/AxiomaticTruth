import PropSnd.NumeralRule.FoundationFreeNames

namespace PropSnd.NumeralRule.FoundationFreeNames
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private shift_pred_def from PropSnd.NumeralRule.FoundationFreeNames
open private formulaFlag_defined from PropSnd.NumeralRule.FoundationFreeNames

omit [V ⊧ₘ* 𝗣𝗔] in
private theorem reversed_pred_def {f g : V → V} (hf : 𝚺₁-Function₁ f) (hg : 𝚺₁-Function₁ g) :
    𝚺₁-Predicate (fun t : V => g t=t → f t=0) := by
  have hS : 𝚫₁.DefinableRel (Function.Graph g) :=
    HierarchySymbol.DefinableFunction.graph_delta hg
  have hp' : 𝚫₁.Definable (fun v : Fin 1 → V => v 0=g (v 0)) :=
    HierarchySymbol.DefinableRel.comp (P:=Function.Graph g) hS
      (HierarchySymbol.DefinableFunction.var 0) (HierarchySymbol.DefinableFunction.var 0)
  have hT : 𝚺₁.DefinableRel (Function.Graph f) := hf
  have hq' : 𝚺₁.Definable (fun v : Fin 1 → V => (0:V)=f (v 0)) :=
    HierarchySymbol.DefinableRel.comp (P:=Function.Graph f) hT
      (HierarchySymbol.DefinableFunction.const 0) (HierarchySymbol.DefinableFunction.var 0)
  have hp : 𝚷₁.Definable (fun v : Fin 1 → V => g (v 0)=v 0) :=
    (.of_deltaOne hp' : 𝚷₁.Definable _).of_iff (fun _ => eq_comm)
  exact HierarchySymbol.Definable.imp hp (hq'.of_iff (fun _ => eq_comm))
set_option maxHeartbeats 1000000 in
theorem flag_zero_of_termShift_eq {t : V} (ht : IsUTerm ℒₒᵣ t) :
    termShift ℒₒᵣ t=t → termFlag t=0 := by
  apply IsUTerm.induction 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact reversed_pred_def termFlag_definable (termShift.definable (L:=ℒₒᵣ))
  · intro z h; simp
  · intro z h
    simp only [termShift_fvar,qqFvar_inj] at h
    exact False.elim ((lt_add_one z).ne h.symm)
  · intro k f v hf hv ih hs
    rw [termShift_func hf hv] at hs
    have he := (qqFunc_inj.mp hs).2.2
    rw [termFlag_func hf hv,vecFlag_zero_iff hv]
    intro i hi
    exact ih i hi (by simpa only [nth_termShiftVec hv hi] using congrArg (fun s : V => s.[i]) he)

theorem vecFlag_zero_of_shift_eq {k v : V} (hv : IsUTermVec ℒₒᵣ k v)
    (hs : termShiftVec ℒₒᵣ k v=v) : vecFlag k v=0 := by
  apply (vecFlag_zero_iff hv).mpr
  intro i hi
  apply (flag_zero_of_termShift_eq (hv.nth hi))
  simpa only [nth_termShiftVec hv hi] using congrArg (fun s : V => s.[i]) hs

set_option maxHeartbeats 1100000 in
theorem flag_zero_of_shift_eq {p : V} (hp : IsUFormula ℒₒᵣ p) :
    shift ℒₒᵣ p=p → formulaFlag p=0 := by
  revert hp
  apply IsUFormula.ISigma1.sigma1_succ_induction
  · exact reversed_pred_def formulaFlag_definable (shift.definable (L:=ℒₒᵣ))
  · intro k r v hr hv hs
    rw [shift_rel hr hv] at hs
    have he := ((qqRel_inj ..).mp hs).2.2
    simpa [formulaFlag,formulaConstruction,hr,hv] using vecFlag_zero_of_shift_eq hv he
  · intro k r v hr hv hs
    rw [shift_nrel hr hv] at hs
    have he := ((qqNRel_inj ..).mp hs).2.2
    simpa [formulaFlag,formulaConstruction,hr,hv] using vecFlag_zero_of_shift_eq hv he
  · simp [formulaFlag,formulaConstruction]
  · simp [formulaFlag,formulaConstruction]
  · intro p q hp hq ihp ihq hs
    rw [shift_and hp hq] at hs
    obtain ⟨hp',hq'⟩ := (qqAnd_inj ..).mp hs
    change formulaConstruction.result ℒₒᵣ 0 (p ^⋏ q)=0
    simpa [formulaFlag,formulaConstruction,hp,hq] using congrArg₂ max (ihp hp') (ihq hq')
  · intro p q hp hq ihp ihq hs
    rw [shift_or hp hq] at hs
    obtain ⟨hp',hq'⟩ := (qqOr_inj ..).mp hs
    change formulaConstruction.result ℒₒᵣ 0 (p ^⋎ q)=0
    simpa [formulaFlag,formulaConstruction,hp,hq] using congrArg₂ max (ihp hp') (ihq hq')
  · intro p hp ih hs
    rw [shift_all hp] at hs
    simpa [formulaFlag,formulaConstruction,hp] using ih ((qqAll_inj ..).mp hs)
  · intro p hp ih hs
    rw [shift_ex hp] at hs
    simpa [formulaFlag,formulaConstruction,hp] using ih ((qqEx_inj ..).mp hs)

theorem closedFormula_iff_shift {p : V} :
    ClosedFormula p ↔ IsFormula ℒₒᵣ p ∧ shift ℒₒᵣ p=p :=
  ⟨fun h => ⟨h.1,shift_eq_of_flag_zero h.1.isUFormula h.2⟩,
   fun h => ⟨h.1,flag_zero_of_shift_eq h.1.isUFormula h.2⟩⟩

end
end PropSnd.NumeralRule.FoundationFreeNames
