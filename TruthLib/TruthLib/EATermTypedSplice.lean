import TruthLib.EATypedSplice
import TruthLib.EARawValueChildren

namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding TruthLib.EAStrings TruthLib.EAFieldLexer
open TruthLib.EAWordScan TruthLib.EALiteralSubstitution
open TruthLib.EATypedTermValues

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem one_add_tsub_one (x : V) : 1+x-1 = x := by
  rw [add_comm,add_tsub_cancel_right]

private theorem value_local' {k : ℕ} {r a i : (Fin k → V) → V}
    (hr : LocallyDelta0Function r) (ha : LocallyDelta0Function a)
    (hi : LocallyDelta0Function i) :
    LocallyDelta0Function (fun v => value (r v) (a v) (i v)) :=
  (EATermValues.value_locallyDelta0 ops).comp (f := ![r,a,a,i])
    (Fin.forall_fin_succ.mpr ⟨hr,Fin.forall_fin_succ.mpr
      ⟨ha,Fin.forall_fin_succ.mpr ⟨ha,Fin.forall_fin_succ.mpr ⟨hi,finZeroElim⟩⟩⟩⟩)

theorem typed_splice_value_local (s width e f root : V)
    (hroot : sort s root ≠ 0)
    {piece : V → V} (hd : LocallyDelta0Function₁ piece)
    (hsize : ∀ j < EA.lh s, 0 < piece j ∧ piece j ≤ Exp.exp width)
    (hVar : ∀ j < EA.lh s, InTree s root j → tag s j = 1 → ∃ n, ParsedPacket (piece j) n 1 ∧
      value s e j = value (tokenize (piece j) (log (piece j)) n) f (n-1))
    (hHead : ∀ j < EA.lh s, tag s j ≠ 1 → HeadPacket (piece j) (arity s j) (tag s j)) :
    ∀ i < EA.lh s, InTree s root i → sort s i = 1 → ∃ n ≤ log (chunk s i width piece hd),
      ParsedPacket (chunk s i width piece hd) n 1 ∧
        value s e i =
          value (tokenize (chunk s i width piece hd)
            (log (chunk s i width piece hd)) n) f (n-1) := by
  let hW := chunk_local s width hd
  let hS := sort_locallyDelta0.comp₂ (.const s) (LocallyDelta0Function.var (V := V) (0 : Fin 1))
  let b := LocallyDelta0Function.var (V := V) (0 : Fin 2)
  let i₀ := LocallyDelta0Function.var (V := V) (1 : Fin 2)
  let hWi := hW.retraction (Fin.succ : Fin 1 → Fin 2)
  intro row hrow htree hs
  suffices out : ∃ n ≤ log (chunk s row width piece hd),
      ParsedPacket (chunk s row width piece hd) n (sort s row) ∧
      (sort s row = 1 → value s e row = value (tokenize (chunk s row width piece hd)
        (log (chunk s row width piece hd)) n) f (n-1)) by
    obtain ⟨n,hn,hN,hV⟩ := out
    exact ⟨n,hn,hs ▸ hN,hV hs⟩
  refine typed_splice_induction s width hd (D := InTree s root)
    (fun j hj _ => hsize j hj) (fun j hj _ => hHead j hj)
    (inTree_locallyDelta0.rel_comp₂ (.const root) (.var 0))
    (fun _ _ hin hj => inTree_trans_of_accepted hroot hin hj)
    (fun i z n => sort s i = 1 → value s e i = value (tokenize z (log z) n) f (n-1))
    ?_ ?_ ?_ ?_ row hrow htree (by simp [hs])
  · exact (LocallyDelta0.eq (hS.retraction Fin.succ) (.const 1)).imp <|
      LocallyDelta0.eq (value_local' (.const s) (.const e) i₀)
        (value_local' (tokenize_local.comp₃ hWi (packetWidth_local.comp₁ hWi) b) (.const f)
          (LocallyDelta0Function.sub.comp₂ b (.const 1)))
  · intro i hi hin h
    by_cases hz : tag s i = 1
    · obtain ⟨n,hN,hV⟩ := hVar i hi hin hz
      exact ⟨n,hN,fun _ => hV⟩
    · have hh := hHead i hi hz
      rw [h] at hh
      have ht : tag s i = 0 := by
        have h' := h
        unfold arity at h'
        dsimp only at h'
        have hle : tag s i ≤ 1 := by
          by_contra hn
          simp only [hn,ite_false] at h'
          repeat' (split at h' <;> simp_all)
        exact lt_one_iff_eq_zero.mp (lt_of_le_of_ne hle hz)
      have hN := parsed_leaf hh
      refine ⟨1,hN,fun _ => ?_⟩
      rw [value_zero ht,tsub_self,value_zero (hh.2.2.trans ht)]
  · intro i _ _ h0 ha _ hsort hh n hN hNF _ hp
    have hk : sort s (left s i) = 1 := hsort.symm.trans hp
    have htag2 : tag s i = 2 := by
      have ht := (unary_sorts h0 ha (by simp [hp])).1
      by_contra hne
      simp [hk,hne] at ht
    rw [hk] at hN
    rw [one_add_tsub_one,value_succ htag2 h0]
    obtain ⟨ht,hv⟩ := raw_value_unary_children f hh hN
    rw [value_succ (ht.trans htag2) hN.2.1,hv,hNF hk]
  · intro i _ _ h0 _ hu _ _ hh k hK₁ hK₂ hK n m hN hM hNF hMF _ hp
    obtain ⟨ht34,hk⟩ : (tag s i = 3 ∨ tag s i = 4) ∧ k = 1 := by
      rcases hK with ⟨ht,h,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
      · exact ⟨ht,h⟩
      all_goals simp [hp] at h
    rw [hk] at hN hM
    specialize hNF (hK₁.trans hk)
    specialize hMF (hK₂.trans hk)
    rw [one_add_tsub_one]
    obtain ⟨ht,hleft,hvL,hvR⟩ := raw_value_binary_children f hh hN hM
    have hpos : 0 < n+m := zero_le.trans_lt (lt_add_of_pos_right n hM.2.1)
    rcases ht34 with h | h
    · rw [value_add h h0 hu,value_add (ht.trans h) hpos hleft,hvL,hvR,hNF,hMF]
    · rw [value_mul h h0 hu,value_mul (ht.trans h) hpos hleft,hvL,hvR,hNF,hMF]

theorem typed_splice_value (s width e f : V)
    {piece : V → V} (hd : LocallyDelta0Function₁ piece)
    (hsize : ∀ j < EA.lh s, 0 < piece j ∧ piece j ≤ Exp.exp width)
    (hVar : ∀ j < EA.lh s, tag s j = 1 → ∃ n, ParsedPacket (piece j) n 1 ∧
      value s e j = value (tokenize (piece j) (log (piece j)) n) f (n-1))
    (hHead : ∀ j < EA.lh s, tag s j ≠ 1 → HeadPacket (piece j) (arity s j) (tag s j)) :
    ∀ i < EA.lh s, sort s i = 1 → ∃ n ≤ log (chunk s i width piece hd),
      ParsedPacket (chunk s i width piece hd) n 1 ∧
        value s e i =
          value (tokenize (chunk s i width piece hd)
            (log (chunk s i width piece hd)) n) f (n-1) := by
  intro i hi hsort
  exact typed_splice_value_local s width e f i (by simp [hsort]) hd hsize
    (fun j hj _ => hVar j hj) hHead i hi ⟨le_rfl,endpoint_le _ _⟩ hsort

theorem reparse_replacementWord_value_local {s n root width e f : V} (hs : RawComplete s n)
    (hRoot : root < n) (hWidth : log s+1 ≤ width)
    {r : V → V} (hr : LocallyDelta0Function₁ r)
    (hcap : ∀ x, r x ≤ Exp.exp width)
    (hVar : let a := tokenize s (log s) n
      ∀ j < n, InTree a root j → tag a j = 1 →
        ∃ m, ParsedPacket (selected a root (tokenWord s (log s) n) r j) m 1 ∧
          value a e j = value
            (tokenize (selected a root (tokenWord s (log s) n) r j)
                      (log (selected a root (tokenWord s (log s) n) r j)) m) f (m-1))
    (hSort : sort (tokenize s (log s) n) root = 1) :
    let a := tokenize s (log s) n
    let w := replacementWord a root width (tokenWord s (log s) n) r (tokenWord_local s (log s) n) hr
    (∃ m ≤ log w, ParsedPacket w m 1) ∧
      value a e root = value (rawTokens w) f (EA.lh (rawTokens w)-1) := by
  let a := tokenize s (log s) n
  let token := tokenWord s (log s) n
  let piece := selected a root token r
  have hA : EA.Seq a ∧ EA.lh a = n := tokenize_table _ _ _
  let ht := tokenWord_local s (log s) n
  let hd := selected_local a root ht hr
  have hsize := selected_size_on_free (root := root) (r := r) hs hWidth (fun x _ => hcap x)
  have hHead := selected_head_name hs root r
  obtain ⟨m,hm,hP,hV⟩ := typed_splice_value_local a width e f root (by simp [a,hSort]) hd hsize
    (fun j hj => hVar j (hA.2 ▸ hj)) (fun j hj h => (hHead j hj h).1) root (hA.2.symm ▸ hRoot)
    ⟨le_rfl,endpoint_le _ _⟩ hSort
  refine ⟨⟨m,hm,hP⟩,?_⟩
  change value a e root = value (rawTokens (chunk a root width piece hd)) f
    (EA.lh (rawTokens (chunk a root width piece hd))-1)
  rw [(rawTokens_spec hP.1).2.1,rawTokens_of_complete hP.1]
  exact hV

/-- Evaluate the actual emitted replacement word; leaf compatibility is only
asked at variable tokens that can occur in the bounded source packet. -/
theorem reparse_replacementWord_value {s n root width e f : V} (hs : RawComplete s n)
    (hRoot : root < n) (hWidth : log s+1 ≤ width)
    {r : V → V} (hr : LocallyDelta0Function₁ r)
    (hcap : ∀ x, r x ≤ Exp.exp width)
    (hVar : let a := tokenize s (log s) n
      ∀ j < n, tag a j = 1 →
        ∃ m, ParsedPacket (selected a root (tokenWord s (log s) n) r j) m 1 ∧
          value a e j = value
            (tokenize (selected a root (tokenWord s (log s) n) r j)
                      (log (selected a root (tokenWord s (log s) n) r j)) m) f (m-1))
    (hSort : sort (tokenize s (log s) n) root = 1) :
    let a := tokenize s (log s) n
    let w := replacementWord a root width (tokenWord s (log s) n) r (tokenWord_local s (log s) n) hr
    (∃ m ≤ log w, ParsedPacket w m 1) ∧
      value a e root = value (rawTokens w) f (EA.lh (rawTokens w)-1) := by
  exact reparse_replacementWord_value_local hs hRoot hWidth hr hcap
    (fun j hj _ => hVar j hj) hSort

end TruthLib.EATypedPrefix
