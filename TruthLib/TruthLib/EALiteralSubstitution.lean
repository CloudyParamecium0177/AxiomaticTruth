import TruthLib.EAFieldLexer
import TruthLib.EAWordScan

namespace TruthLib.EALiteralSubstitution
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EAStrings TruthLib.EAWordScan

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def cursor (s m j : V) : V := π₁ (lexRow s m j)

private theorem cursor_local :
    LocallyDelta0Function (fun u : Fin 3 → V => cursor (u 0) (u 1) (u 2)) :=
  LocallyDelta0Function.pi₁.comp₁ lexRow_local

noncomputable def beginToken (s m j : V) : V := if j=0 then 0 else cursor s m (j-1)

private theorem beginToken_local :
    LocallyDelta0Function (fun u : Fin 3 → V => beginToken (u 0) (u 1) (u 2)) := by
  let f (i : Fin 3) := LocallyDelta0Function.var (V := V) i
  exact LocallyDelta0Function.ite (LocallyDelta0.eq (f 2) (.const 0)) (.const 0)
    (cursor_local.comp₃ (f 0) (f 1) (LocallyDelta0Function.sub.comp₂ (f 2) (.const 1)))

theorem cursor_bounds {s m j : V} (h : lexRow s m j ≠ 0) :
    beginToken s m j < cursor s m j ∧ cursor s m j ≤ m := by
  rcases eq_zero_or_pos j with rfl | hj
  · unfold beginToken cursor
    rw [lexRow_zero]
    have hs : lexStep s m 0 ≠ 0 := lexRow_zero s m ▸ h
    simpa using And.intro (lexStep_advances hs).1 (lexStep_advances hs).2.1
  · obtain ⟨k,rfl⟩ := eq_succ_of_pos hj
    have hc : π₁ (lexRow s m k) ≠ 0 := by
      intro he
      exact h (by simp [lexRow_succ,he])
    rw [lexRow_succ,ite_eq_right hc] at h
    have H := lexStep_advances h
    unfold beginToken cursor
    rw [lexRow_succ,ite_eq_right hc]
    simp only [add_tsub_cancel_right, show k+1 ≠ 0 from (lt_of_le_of_lt zero_le (lt_add_one k)).ne.symm,
      ite_false]
    exact ⟨H.1,H.2.1⟩

/-- The exact original binary word of token row i, numbered from the
right, preserving the tag, delimiter, and leading zero bits. -/
noncomputable def tokenWord (s m n i : V) : V :=
  let j := n-1-i
  let st := beginToken s m j
  let w := cursor s m j - st
  block w (frontField s m st w)

theorem tokenWord_local (s m n : V) : LocallyDelta0Function₁ (tokenWord s m n) := by
  let v := LocallyDelta0Function.var (V := V) (0 : Fin 1)
  let cj := LocallyDelta0Function.sub.comp₂ (.const (n-1)) v
  let st := beginToken_local.comp₃ (.const s) (.const m) cj
  let cu := cursor_local.comp₃ (.const s) (.const m) cj
  let w := LocallyDelta0Function.sub.comp₂ cu st
  have hfield := frontField_local.comp (f := ![fun _ => s,fun _ => m,_,_])
    (Fin.forall_fin_succ.mpr ⟨LocallyDelta0Function.const s,Fin.forall_fin_succ.mpr
      ⟨LocallyDelta0Function.const m,Fin.forall_fin_succ.mpr
        ⟨st,Fin.forall_fin_succ.mpr ⟨w,finZeroElim⟩⟩⟩⟩)
  exact LocallyDelta0Function.add.comp₂ (LocallyDelta0Function.exp.comp₁ w) hfield

theorem tokenWord_bound {s m n i : V} (h : ScanComplete s m n) (hi : i < n) :
    0 < tokenWord s m n i ∧ tokenWord s m n i ≤ Exp.exp (m+1) := by
  let j := n-1-i
  have hj : j < n := lt_of_le_of_lt tsub_le_self
    (pred_lt_self_of_pos (lt_of_le_of_lt zero_le hi))
  have hC := (cursor_bounds (h.1 j hj)).2
  let st := beginToken s m j
  let w := cursor s m j - st
  have hw : w ≤ m := tsub_le_self.trans hC
  have hh : frontField s m st w < Exp.exp w := frontField_lt _ _ _ _
  change 0 < block w (frontField s m st w) ∧ _
  exact ⟨block_pos _ _,(code_lt (block_pos _ _)).le.trans (EA.exp_monotone_le.mpr
    (by rw [log_block hh]; exact add_le_add_left hw 1))⟩

/-- From an actual complete raw packet, select the exact original
binary token words or supplied replacement words and assemble all
output rows inside EA. This is the literal substitution chart, not a
claim of output re-lexing or a satisfaction interpretation. -/
theorem raw_substitution_chart {s m n width : V} (h : ScanComplete s m n) (hn : 0 < n)
    (hw : m+1 ≤ width) {replacement : V → V} (hr : LocallyDelta0Function₁ replacement)
    (hR : ∀ x, replacement x ≤ Exp.exp width) :
    ∃ T : V, Seq T ∧ lh T = n ∧
      EA.znth T 0 = selected (tokenize s m n) (n-1) (tokenWord s m n) replacement 0 ∧
      (∀ i < n-1, EA.znth T (i+1) = append
        (selected (tokenize s m n) (n-1) (tokenWord s m n) replacement (i+1)) (EA.znth T i)) ∧
      (∀ i < n, EA.znth T i ≤ Exp.exp ((i+1)*width)) := by
  have hn' := sub_add_self_of_le (pos_iff_one_le.mp hn)
  have hb (i : V) (hi : i ≤ n-1) : i < n := by
    rw [← hn']; exact lt_succ_iff_le.mpr hi
  have htoken (i : V) (hi : i ≤ n-1) : 0 < tokenWord s m n i ∧ tokenWord s m n i ≤ Exp.exp width :=
    let b := tokenWord_bound h (hb i hi)
    ⟨b.1,b.2.trans (EA.exp_monotone_le.mpr hw)⟩
  obtain ⟨T,hs,hL,h0,hSucc,hBound⟩ := substitution_chart (tokenize s m n) (n-1)
    width (tokenWord_local s m n) hr htoken hR
  refine ⟨T,hs,hL.trans hn',h0,hSucc,?_⟩
  intro i hi
  exact hBound i (by rw [← hn'] at hi; exact lt_succ_iff_le.mp hi)

end TruthLib.EALiteralSubstitution
