import TruthLib.EALexicalEmbedding
import TruthLib.EALiteralSubstitution

/-! Complete raw scans concatenate, including at nonstandard token
lengths. The proof compares actual lexer rows, not an inferred list. -/
namespace TruthLib.EAFieldLexer
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAStrings TruthLib.EALiteralSubstitution

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem lexRow_cursor_pos {s m i : V} (h : lexRow s m i ≠ 0) :
    0 < π₁ (lexRow s m i) := (zero_le.trans_lt (cursor_bounds h).1)

private theorem pair_nonzero_of_fst_pos {x y : V} (h : 0 < x) : (⟪x,y⟫ : V) ≠ 0 := by
  intro he
  have e := congrArg (fun x : V => π₁ x) he
  have hz : π₁ (0:V) = 0 := le_antisymm (pi₁_le_self 0) zero_le
  have he' : x = 0 := by simpa only [pi₁_pair,hz] using e
  exact h.ne' he'

private theorem embed_rows {s m t n a : V} (h : FieldEmbedding s m t n a)
    {d count : V} (hs : ∀ j < count, lexRow s m j ≠ 0)
    (seed : d=0 ∧ a=0 ∨ ∃ b, d=b+1 ∧ π₁ (lexRow t n b)=a ∧ 0<a) :
    ∀ j < count, lexRow t n (d+j) = ⟪a+π₁ (lexRow s m j),π₂ (lexRow s m j)⟫ := by
  have hP : LocallyDelta0Pred fun j : V => j < count →
      lexRow t n (d+j) = ⟪a+π₁ (lexRow s m j),π₂ (lexRow s m j)⟫ := by
    let x := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let c (v : V) := LocallyDelta0Function.const (k := 1) v
    let w := lexRow_local.comp₃ (c s) (c m) x
    let y := lexRow_local.comp₃ (c t) (c n) (LocallyDelta0Function.add.comp₂ (c d) x)
    let z := LocallyDelta0Function.add.comp₂ (c a) (LocallyDelta0Function.pi₁.comp₁ w)
    exact (LocallyDelta0.lt x (c count)).imp (LocallyDelta0.eq y
      (LocallyDelta0Function.pairing.comp₂ z (LocallyDelta0Function.pi₂.comp₁ w)))
  apply LocallyDelta0Pred.succ_induction hP
  · intro hz
    have h0 := hs 0 hz
    rw [lexRow_zero] at h0
    rw [add_zero,lexRow_zero]
    rcases seed with ⟨rfl,rfl⟩ | ⟨b,rfl,he,ha⟩
    · rw [lexRow_zero]
      simpa only [zero_add] using h.lexStep_success h0
    · rw [lexRow_succ,he,ite_eq_right ha.ne']
      simpa only [add_zero] using h.lexStep_success h0
  · intro i ih hi
    have hi' := (lt_add_one i).trans hi
    have hpos := lexRow_cursor_pos (hs i hi')
    have hpos' : 0 < a+π₁ (lexRow s m i) := zero_le.trans_lt (lt_add_of_pos_right a hpos)
    have hNext := hs (i+1) hi
    rw [lexRow_succ,ite_eq_right hpos.ne'] at hNext
    rw [← add_assoc,lexRow_succ,ih hi',pi₁_pair,ite_eq_right hpos'.ne',
      lexRow_succ,ite_eq_right hpos.ne']
    exact h.lexStep_success hNext

/-- In the left segment of a concatenation both the cursor and token
are unchanged. In the right segment the cursor is translated by the
left bit width, but the token is unchanged. -/
theorem rawConcat_rows {p q u v : V} (hp : RawComplete p u) (hq : RawComplete q v) :
    (∀ j < u,
      lexRow (append p q) (log (append p q)) j =
        ⟪π₁ (lexRow p (log p) j),π₂ (lexRow p (log p) j)⟫) ∧
    (∀ j < v,
      lexRow (append p q) (log (append p q)) (u+j) =
        ⟪log p + π₁ (lexRow q (log q) j),π₂ (lexRow q (log q) j)⟫) := by
  have hL := embed_rows (append_left_embedding hp.1 hq.1) hp.2.1
    (d := 0) (by exact .inl ⟨rfl,rfl⟩)
  have hL' : ∀ j < u, lexRow (append p q) (log (append p q)) j =
      ⟪π₁ (lexRow p (log p) j),π₂ (lexRow p (log p) j)⟫ :=
    fun j hj => by simpa only [zero_add] using hL j hj
  refine ⟨hL',embed_rows (append_right_embedding hp.1 hq.1) hq.2.1 ?_⟩
  rcases hp.2.2 with ⟨hz,hm⟩ | ⟨hu,hm⟩
  · exact .inl ⟨hz,hm⟩
  · obtain ⟨k,rfl⟩ := eq_succ_of_pos hu
    rw [add_tsub_cancel_right] at hm
    refine .inr ⟨k,rfl,?_,?_⟩
    · rw [hL' k (lt_add_one _),pi₁_pair,hm]
    · rw [← hm]
      exact lexRow_cursor_pos (hp.2.1 k (lt_add_one _))

theorem rawConcat_complete {p q u v : V} (hp : RawComplete p u) (hq : RawComplete q v) :
    RawComplete (append p q) (u+v) := by
  obtain ⟨hL,hR⟩ := rawConcat_rows hp hq
  refine ⟨append_pos _ _,?_,?_⟩
  · intro i hi
    by_cases h : i < u
    · rw [hL i h]
      exact pair_nonzero_of_fst_pos (lexRow_cursor_pos (hp.2.1 _ h))
    · have hU : u ≤ i := le_of_not_gt h
      have hV : i-u < v := (tsub_lt_iff_left hU).mpr (by simpa [add_comm] using hi)
      have hI : u+(i-u) = i := add_tsub_self_of_le hU
      rw [← hI,hR _ hV]
      exact pair_nonzero_of_fst_pos (zero_le.trans_lt (lt_add_of_pos_right _ (lexRow_cursor_pos (hq.2.1 _ hV))))
  · rcases hq.2.2 with ⟨rfl,hmQ⟩ | ⟨hv,hmQ⟩
    · rw [add_zero]
      have hmConcat : log (append p q) = log p := by rw [log_append hp.1 hq.1,hmQ,add_zero]
      rcases hp.2.2 with ⟨hz,hm⟩ | ⟨hu,hm⟩
      · exact .inl ⟨hz,hmConcat.trans hm⟩
      · exact .inr ⟨hu,by rw [hL _ (pred_lt_self_of_pos hu),pi₁_pair,hm,hmConcat]⟩
    · refine .inr ⟨lt_of_lt_of_le hv le_add_self,?_⟩
      have hh : u+v-1 = u+(v-1) := add_tsub_assoc_of_le (pos_iff_one_le.mp hv) u
      rw [hh,hR _ (pred_lt_self_of_pos hv),pi₁_pair,hmQ,log_append hp.1 hq.1]

end TruthLib.EAFieldLexer
