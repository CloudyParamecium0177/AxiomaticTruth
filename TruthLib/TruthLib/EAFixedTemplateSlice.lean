import TruthLib.EAFixedTemplateTyping
import TruthLib.EARawChildParse

/-! Actual F/G compiler is invariant under literal raw subtree slicing. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EAStrings TruthLib.EAFormulaTemplates
open TruthLib.EAFixedGraphWords TruthLib.EATypedFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem F_locallyDelta0 (p : Templates V) (s : V) :
    LocallyDelta0Function₁ (F p skeleton s) :=
  ((construction p skeleton).result_locallyDelta0).comp
     (f := ![(· 0),fun _ => s])
     (Fin.forall_fin_succ.mpr ⟨.var 0,Fin.forall_fin_succ.mpr ⟨.const s,finZeroElim⟩⟩)

theorem TokenEmbedding.logicalTag_eq {s t d i : V} (h : TokenEmbedding s t d)
    (hi : i < EA.lh s) : logicalTag t (d+i) = logicalTag s i := by
  simp [logicalTag,h.tag_eq hi]

/-- On an accepted subtree of either raw packet, the concrete compiler has
the same bit output, not merely a syntactically equivalent new formula. -/
theorem TokenEmbedding.F_eq {s t d : V} (h : TokenEmbedding s t d) (p : Templates V) :
    ∀ i < EA.lh s, sort s i = 2 → F p skeleton t (d+i) = F p skeleton s i := by
  let P (i : V) := i < EA.lh s → sort s i = 2 →
    F p skeleton t (d+i) = F p skeleton s i
  have hP : LocallyDelta0Pred P := by
    let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let sh := LocallyDelta0Function.add.comp₂ (.const d) i
    exact (LocallyDelta0.lt i (.const (EA.lh s))).imp
      ((LocallyDelta0.eq (sort_locallyDelta0.comp₂ (.const s) i) (.const 2)).imp
        (LocallyDelta0.eq ((F_locallyDelta0 p t).comp₁ sh) (F_locallyDelta0 p s)))
  apply LocallyDelta0Pred.order_induction hP
  intro i ih hi hs
  have hne : sort s i ≠ 0 := by rw [hs]; simp
  have ht : sort t (d+i) = 2 := (h.subtree i hi hne).1.trans hs
  have he := h.logicalTag_eq hi
  rw [F_G_typed p ht,F_G_typed p hs]
  congr 1
  change emitG p (logicalTag t (d+i)) (F p skeleton t (left t (d+i))) (F p skeleton t (right t (d+i))) =
    emitG p (logicalTag s i) (F p skeleton s (left s i)) (F p skeleton s (right s i))
  rw [he]
  have sl (hpos : 0 < i) : left t (d+i) = d+left s i :=
    add_tsub_assoc_of_le (pos_iff_one_le.mp hpos) d
  rcases formulaChildCases hs with h0 | ⟨ht,hl,hsL⟩ | ⟨ht,hl,hr,hsL,hsR⟩
  · simp [emitG,h0]
  · have hp : 0 < i := zero_le.trans_lt hl
    rw [sl hp,ih _ hl (hl.trans hi) hsL]
    rcases ht with h1 | h4 | h5
    · simp [emitG,h1]
    · simp [emitG,h4]
    · simp [emitG,h5]
  · have hp : 0 < i := zero_le.trans_lt hl
    have hnL : sort s (left s i) ≠ 0 := by rw [hsL]; simp
    have hlE := (h.subtree (left s i) (hl.trans hi) hnL).2
    have htwo : (2:V) ≤ endpoint s (left s i) := by
      have htag : tag s i = 7 ∨ tag s i = 8 := by
        by_contra htag
        have h7 : tag s i ≠ 7 := fun e => htag (.inl e)
        have h8 : tag s i ≠ 8 := fun e => htag (.inr e)
        simp only [logicalTag,ite_eq_right h7,ite_eq_right h8] at ht
        split at ht
        · simp at ht
        split at ht
        · simp at ht
        split at ht
        · simp at ht
        split at ht <;> simp at ht
      have ha : arity s i = 2 := by
        have hn : arity s i ≠ 3 := fun hx => hne (sort_invalid hx)
        unfold arity at hn ⊢
        dsimp only at hn ⊢
        by_cases h1 : ¬EA.Seq s ∨ EA.lh s ≤ i
        · simp [h1] at hn
        simp only [ite_eq_right h1] at hn ⊢
        by_cases h2 : (tag s i ≠ 1 ∧ tag s i ≠ 9 ∧ tag s i ≠ 10) ∧ name s i ≠ 0
        · simp [h2] at hn
        simp only [ite_eq_right h2]
        rcases htag with h7 | h8
        · simp [h7]
        · simp [h8]
      have hu : 1 < endpoint s (left s i) := by
        rcases sort_branch hne with hz | ⟨_,h1,_⟩ | ⟨_,_,hu,_,_⟩
        · rw [ha] at hz; simp at hz
        · rw [ha] at h1; simp at h1
        · exact hu
      rw [← one_add_one_eq_two]
      exact lt_iff_succ_le.mp hu
    have sr : right t (d+i) = d+right s i := by
      unfold right
      rw [sl hp,hlE,add_tsub_assoc_of_le htwo]
    rw [sl hp,sr,ih _ hl (hl.trans hi) hsL,ih _ hr (hr.trans hi) hsR]

theorem TokenEmbedding.G_eq {s t d i : V} (h : TokenEmbedding s t d) (p : Templates V)
    (hi : i < EA.lh s) (hs : sort s i = 2) :
    G p skeleton t (d+i) = G p skeleton s i := by
  have hne : sort s i ≠ 0 := by rw [hs]; simp
  have ht : sort t (d+i) = 2 := (h.subtree i hi hne).1.trans hs
  have hF := h.F_eq p i hi hs
  rw [F_G_typed p ht, F_G_typed p hs] at hF
  -- Distinct leading-one words cannot become equal after adding the same
  -- literal prefix; use the known positive children and strip equal width.
  have hs' : 0 < G p skeleton s i := emitG_pos _ _ _ _
  have ht' : 0 < G p skeleton t (d+i) := emitG_pos _ _ _ _
  have hlog := congrArg log hF
  rw [log_append (p.pos 0) ht',log_append (p.pos 0) hs'] at hlog
  have he := add_left_cancel hlog
  rw [append_eq_mul_payload (p.pos 0) ht',append_eq_mul_payload (p.pos 0) hs',he] at hF
  have hpay := add_left_cancel hF
  calc
    _ = Exp.exp (log (G p skeleton t (d+i))) +
        (G p skeleton t (d+i) - Exp.exp (log (G p skeleton t (d+i)))) :=
      (add_tsub_self_of_le (exp_log_le_self ht')).symm
    _ = Exp.exp (log (G p skeleton s i)) + (G p skeleton s i - Exp.exp (log (G p skeleton s i))) := by
      rw [he,hpay]
    _ = _ := add_tsub_self_of_le (exp_log_le_self hs')

end TruthLib.EATypedPrefix

namespace TruthLib.EAPaperLeafChildGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix TruthLib.EAFormulaTemplates
open TruthLib.EATypedFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem subtreeWord_compiles_same (p : Templates V) {s n i : V}
    (hs : RawComplete s n) (hi : i < n) (hf : sort (rawTokens s) i = 2) :
    let t := rawTokens s
    let z := subtreeWord s t n i
    let d := endpoint t i-1
    let k := i+1-d-1
    F p skeleton (rawTokens z) k = F p skeleton t i ∧
    G p skeleton (rawTokens z) k = G p skeleton t i := by
  let t := rawTokens s
  let z := subtreeWord s t n i
  let d := endpoint t i-1
  let c := i+1-d
  let k := c-1
  have hacc : sort t i ≠ 0 := by rw [hf]; simp
  obtain ⟨hz,he,hi',hS,_⟩ := subtreeWord_reparse hs hi hacc
  have hk : k < EA.lh (rawTokens z) := by
    rw [(rawTokens_spec hz).2.1]
    change c-1<c
    apply pred_lt_self_of_pos
    have hd : d+1 = endpoint t i := sub_add_self_of_le
      (pos_iff_one_le.mp (endpoint_pos_of_sort _ _ hacc))
    have hle : d ≤ i := le_of_add_le_add_right (hd ▸ endpoint_le t i)
    by_contra h0
    have hzero : c=0 := le_antisymm (le_of_not_gt h0) zero_le
    have hbad : i+1 ≤ d := tsub_eq_zero_iff_le.mp hzero
    exact (lt_add_one i).not_ge (hbad.trans hle)
  have hg : sort (rawTokens z) k = 2 := hS.trans hf
  have H := he.F_eq p k hk hg
  have H' := he.G_eq p hk hg
  rw [hi'] at H H'
  exact ⟨H.symm,H'.symm⟩

end TruthLib.EAPaperLeafChildGraph
