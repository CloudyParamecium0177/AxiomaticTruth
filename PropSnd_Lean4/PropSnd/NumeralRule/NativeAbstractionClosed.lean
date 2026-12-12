import PropSnd.NumeralRule.NativeClosedByInstantiation
import PropSnd.NumeralRule.FoundationFreeNamesExact

/-! Native abstraction leaves a genuinely closed formula literally
unchanged, not only equivalent. -/
namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeAbstraction
set_option maxHeartbeats 3000000
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open PropSnd.NumeralRule.FoundationFreeNames (termFlag vecFlag formulaFlag vecFlag_zero_iff
  termFlag_func flag_zero_of_shift_eq termFlag_definable)

open private shift_pred_def from PropSnd.NumeralRule.FoundationFreeNames

private theorem abs_term_flag {t : V} (ht : IsUTerm ℒₒᵣ t) (d x : V) :
    termFlag t = 0 → absTerm d x t = t := by
  apply IsUTerm.induction (L:=ℒₒᵣ) 𝚺 ?_ ?_ ?_ ?_ t ht
  · exact shift_pred_def termFlag_definable
      (HierarchySymbol.DefinableFunction₃.comp (F := absTerm) (hF := absTerm_definable)
        (HierarchySymbol.DefinableFunction.const d) (HierarchySymbol.DefinableFunction.const x)
        (HierarchySymbol.DefinableFunction.var (0 : Fin 1)))
  · intro z _; simp
  · intro z; simp
  · intro k f v hf hv ih H
    have hv₀ : vecFlag k v = 0 := by simpa [termFlag_func hf hv] using H
    rw [absTerm_func d x hf hv]
    congr 1
    apply nth_ext' k (absTerms_len d x hv) hv.1.symm
    intro i hi
    rw [absTerms_nth d x hv hi,ih i hi ((vecFlag_zero_iff hv).mp hv₀ i hi)]

private theorem abs_vec_flag {k v : V} (hv : IsUTermVec ℒₒᵣ k v) (d x : V) (H : vecFlag k v=0) :
    absTerms d x k v = v := by
  apply nth_ext' k (absTerms_len d x hv) hv.1.symm
  intro i hi
  rw [absTerms_nth d x hv hi,abs_term_flag (hv.2 i hi) d x ((vecFlag_zero_iff hv).mp H i hi)]

open PropSnd.NumeralRule.FoundationFreeNames in
theorem abstractFree_of_flag {p : V} (hp : IsUFormula ℒₒᵣ p) (x : V) :
    ∀ d, formulaFlag p = 0 → abstractFree d x p = p := by
  revert hp
  apply IsUFormula.ISigma1.pi1_succ_induction
  · definability
  · intro k r v hr hv d h
    have e : vecFlag k v=0 := by
      simpa [formulaFlag,FoundationFreeNames.formulaConstruction,hr,hv] using h
    rw [abstractFree_rel d x hr hv,abs_vec_flag hv d x e]
  · intro k r v hr hv d h
    have e : vecFlag k v=0 := by
      simpa [formulaFlag,FoundationFreeNames.formulaConstruction,hr,hv] using h
    rw [abstractFree_nrel d x hr hv,abs_vec_flag hv d x e]
  · intro d _; exact abstractFree_verum d x
  · intro d _; exact abstractFree_falsum d x
  · intro p q hp hq ihp ihq d h
    have h' : max (formulaFlag p) (formulaFlag q)=0 := by
      simpa [formulaFlag,FoundationFreeNames.formulaConstruction,hp,hq] using h
    rw [abstractFree_and d x hp hq,
      ihp d (nonpos_iff_eq_zero.mp (h' ▸ le_max_left ..)),
      ihq d (nonpos_iff_eq_zero.mp (h' ▸ le_max_right ..))]
  · intro p q hp hq ihp ihq d h
    have h' : max (formulaFlag p) (formulaFlag q)=0 := by
      simpa [formulaFlag,FoundationFreeNames.formulaConstruction,hp,hq] using h
    rw [abstractFree_or d x hp hq,
      ihp d (nonpos_iff_eq_zero.mp (h' ▸ le_max_left ..)),
      ihq d (nonpos_iff_eq_zero.mp (h' ▸ le_max_right ..))]
  · intro p hp ih d h
    rw [abstractFree_all d x hp,ih (d+1) (by simpa [formulaFlag,FoundationFreeNames.formulaConstruction,hp] using h)]
  · intro p hp ih d h
    rw [abstractFree_ex d x hp,ih (d+1) (by simpa [formulaFlag,FoundationFreeNames.formulaConstruction,hp] using h)]

theorem abstractFree_encoded_closed {v : V} (hv : Code.Sent v) (d x : V) :
    abstractFree d x (encodeFormula v) = encodeFormula v := by
  have h := (encode_signed v).1
  exact abstractFree_of_flag h.isUFormula x d (flag_zero_of_shift_eq h.isUFormula (encodeFormula_closed_shift hv))

theorem abstractFree_encoded_closed_neg {v : V} (hv : Code.Sent v) (d x : V) :
    abstractFree d x (neg ℒₒᵣ (encodeFormula v)) = neg ℒₒᵣ (encodeFormula v) := by
  rw [←(encode_signed v).2.2,←show encodeFormula (Code.neg v) = encodeComplement v by simp [encodeFormula,encodeComplement,formulaPair_neg]]
  exact abstractFree_encoded_closed (Code.sentNeg v hv) d x

end
end PropSnd.NumeralRule.NamedEncode
