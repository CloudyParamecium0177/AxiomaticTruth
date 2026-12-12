import TruthLib.EAChunkWord
import TruthLib.EARawHead

/-! Reparse literal substitution output at arbitrary internal depth. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding TruthLib.EAStrings TruthLib.EAFieldLexer
open TruthLib.EAWordScan TruthLib.EALiteralSubstitution

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem nonvar {t i : V} (h : arity t i = 1 ∨ arity t i = 2) :
    tag t i ≠ 1 := by
  intro e
  rcases h with h | h
  all_goals
    unfold arity at h
    simp only [e] at h
    repeat' (split at h <;> simp_all)

theorem binary_tags {t i : V} (h : arity t i = 2) :
    tag t i = 3 ∨ tag t i = 4 ∨ tag t i = 5 ∨ tag t i = 7 ∨ tag t i = 8 := by
  by_contra h'
  unfold arity at h
  dsimp only at h
  rw [ite_eq_right h'] at h
  repeat' (split at h <;> simp_all)

theorem unary_sorts {t i : V} (hi : 0 < i) (ha : arity t i = 1) (hp : sort t i ≠ 0) :
    sort t (left t i) = (if tag t i = 2 then 1 else 2) ∧ sort t i = sort t (left t i) := by
  rw [sort_recur t i] at hp ⊢
  by_cases h : tag t i = 2
  · by_cases he : sort t (left t i) = 1
    · simp [sortStep,ha,hi.ne',h,he]
    · simp [sortStep,ha,hi.ne',h,he] at hp
  · by_cases he : sort t (left t i) = 2
    · simp [sortStep,ha,hi.ne',h,he]
    · simp [sortStep,ha,hi.ne',h,he] at hp

theorem binary_sorts {t i : V} (hi : 0 < i) (ha : arity t i = 2)
    (hu : 1 < endpoint t (left t i)) (hp : sort t i ≠ 0) :
    ∃ k, sort t (left t i) = k ∧ sort t (right t i) = k ∧ BinarySorts (tag t i) k (sort t i) := by
  have tags := binary_tags ha
  rw [sort_recur t i] at hp ⊢
  rcases tags with h | h | h | h | h
  · refine ⟨1,?_⟩
    by_cases he : sort t (left t i) = 1 ∧ sort t (right t i) = 1
    · simp [sortStep,ha,hi.ne',hu,h,he.1,he.2,BinarySorts]
    · simp [sortStep,ha,hi.ne',hu,h,he] at hp
  · refine ⟨1,?_⟩
    by_cases he : sort t (left t i) = 1 ∧ sort t (right t i) = 1
    · simp [sortStep,ha,hi.ne',hu,h,he.1,he.2,BinarySorts]
    · simp [sortStep,ha,hi.ne',hu,h,he] at hp
  · refine ⟨1,?_⟩
    by_cases he : sort t (left t i) = 1 ∧ sort t (right t i) = 1
    · simp [sortStep,ha,hi.ne',hu,h,he.1,he.2,BinarySorts]
    · simp [sortStep,ha,hi.ne',hu,h,he] at hp
  · refine ⟨2,?_⟩
    by_cases he : sort t (left t i) = 2 ∧ sort t (right t i) = 2
    · simp [sortStep,ha,hi.ne',hu,h,he.1,he.2,BinarySorts]
    · simp [sortStep,ha,hi.ne',hu,h,he] at hp
  · refine ⟨2,?_⟩
    by_cases he : sort t (left t i) = 2 ∧ sort t (right t i) = 2
    · simp [sortStep,ha,hi.ne',hu,h,he.1,he.2,BinarySorts]
    · simp [sortStep,ha,hi.ne',hu,h,he] at hp

theorem parsedPacket_local :
    LocallyDelta0 (fun v : Fin 3 → V => ParsedPacket (v 0) (v 1) (v 2)) := by
  let f (i : Fin 3) := LocallyDelta0Function.var (V := V) i
  let hM := packetWidth_local.comp₁ (f 0)
  let hT := tokenize_local.comp₃ (f 0) hM (f 1)
  let hR := LocallyDelta0Function.sub.comp₂ (f 1) (.const 1)
  exact (rawComplete_local.rel_comp₂ (f 0) (f 1)).and
    ((LocallyDelta0.lt (.const 0) (f 1)).and
      ((LocallyDelta0.eq (endpoint_locallyDelta0.comp₂ hT hR) (.const 1)).and
        (LocallyDelta0.eq (sort_locallyDelta0.comp₂ hT hR) (f 2))))

/-- Induction for a *reparsed* splice, over any subtree-closed set D of rows.
P sees the old row, the literal output packet and its new lexical count.
Only its restriction to the actual scan has to be locally bounded-definable.
The induction itself supplies the count bound, the child parses, the parent
parse and the left/right order. Neither induction on an external tree nor an
assumption that the output is well formed is needed. -/
theorem typed_splice_induction (s width : V) {piece : V → V} (hd : LocallyDelta0Function₁ piece)
    {D : V → Prop} (hsize : ∀ j < EA.lh s, D j → 0 < piece j ∧ piece j ≤ Exp.exp width)
    (hHead : ∀ j < EA.lh s, D j → tag s j ≠ 1 → HeadPacket (piece j) (arity s j) (tag s j))
    (hD : LocallyDelta0Pred D)
    (sub : ∀ i j, D i → InTree s i j → D j)
    (P : V → V → V → Prop) :
    let w := fun i => chunk s i width piece hd
    LocallyDelta0 (fun v : Fin 2 → V => P (v 1) (w (v 1)) (v 0)) →
    (∀ i < EA.lh s, D i → arity s i = 0 →
      ∃ n, ParsedPacket (piece i) n 1 ∧ P i (piece i) n) →
    (∀ i < EA.lh s, D i → 0 < i → arity s i = 1 →
      sort s (left s i) ≠ 0 → sort s i = sort s (left s i) →
      HeadPacket (piece i) 1 (tag s i) →
      ∀ n, ParsedPacket (w (left s i)) n (sort s (left s i)) →
        P (left s i) (w (left s i)) n →
        ParsedPacket (append (piece i) (w (left s i))) (1+n) (sort s i) →
        P i (append (piece i) (w (left s i))) (1+n)) →
    (∀ i < EA.lh s, D i → 0 < i → arity s i = 2 → 1 < endpoint s (left s i) →
      sort s (left s i) ≠ 0 → sort s (right s i) ≠ 0 →
      HeadPacket (piece i) 2 (tag s i) →
      ∀ k, sort s (left s i) = k → sort s (right s i) = k → BinarySorts (tag s i) k (sort s i) →
      ∀ n m, ParsedPacket (w (left s i)) n k → ParsedPacket (w (right s i)) m k →
        P (left s i) (w (left s i)) n → P (right s i) (w (right s i)) m →
        ParsedPacket (append (piece i) (append (w (left s i)) (w (right s i)))) (1+(n+m)) (sort s i) →
        P i (append (piece i) (append (w (left s i)) (w (right s i)))) (1+(n+m))) →
    ∀ i < EA.lh s, D i → sort s i ≠ 0 →
      ∃ n ≤ log (w i), ParsedPacket (w i) n (sort s i) ∧ P i (w i) n := by
  intro w localP leaf unary binary
  let hW := chunk_local s width hd
  let a := LocallyDelta0Function.var (V := V) (0 : Fin 1)
  let b := LocallyDelta0Function.var (V := V) (0 : Fin 2)
  let hS := sort_locallyDelta0.comp₂ (.const s) a
  have pred : LocallyDelta0Pred fun i : V => i < EA.lh s → D i → sort s i ≠ 0 →
      ∃ n ≤ log (w i), ParsedPacket (w i) n (sort s i) ∧ P i (w i) n :=
    (LocallyDelta0.lt a (.const (EA.lh s))).imp <| hD.imp <| (LocallyDelta0.eq hS (.const 0)).not.imp <|
      LocallyDelta0.bexs_le_function (packetWidth_local.comp₁ hW)
        ((parsedPacket_local.comp₃ (hW.retraction Fin.succ) b (hS.retraction Fin.succ)).and localP)
  apply LocallyDelta0Pred.order_induction pred
  intro i ih hi active hp
  have hsi := hsize i hi active
  dsimp only [w]
  rcases sort_branch hp with h | ⟨h0,ha,hL⟩ | ⟨h0,ha,hu,hL,hR⟩
  · obtain ⟨n,hN,hP⟩ := leaf i hi active h
    rw [chunk_leaf h hd hsi,sort_leaf h]
    exact ⟨n,rawComplete_le hN.1,hN,hP⟩
  · have dl := sub i _ active ((inTree_unary h0 ha).mpr (Or.inr ⟨le_rfl,endpoint_le _ _⟩))
    obtain ⟨n,_,hN,hP⟩ := ih _ (left_lt h0) ((left_lt h0).trans hi) dl hL
    have hh := hHead i hi active (nonvar (.inl ha))
    rw [ha] at hh
    have hsort := unary_sorts h0 ha hp
    have hOut : ParsedPacket (append (piece i) (w (left s i))) (1+n) (sort s i) := by
      rw [hsort.2]; exact parsed_unary hh hN hsort.1
    rw [chunk_unary h0 ha hd hsi]
    exact ⟨1+n,rawComplete_le hOut.1,hOut,unary i hi active h0 ha hL hsort.2 hh n hN hP hOut⟩
  · have dl := sub i _ active ((inTree_binary h0 ha hu).mpr (.inr (.inl ⟨le_rfl,endpoint_le _ _⟩)))
    have dr := sub i _ active ((inTree_binary h0 ha hu).mpr (.inr (.inr ⟨le_rfl,endpoint_le _ _⟩)))
    obtain ⟨n,_,hN,hP⟩ := ih _ (left_lt h0) ((left_lt h0).trans hi) dl hL
    obtain ⟨m,_,hM,hQ⟩ := ih _ (right_lt h0 hu) ((right_lt h0 hu).trans hi) dr hR
    obtain ⟨k,hK₁,hK₂,hK⟩ := binary_sorts h0 ha hu hp
    rw [hK₁] at hN
    rw [hK₂] at hM
    have hh := hHead i hi active (nonvar (.inr ha))
    rw [ha] at hh
    have hOut := parsed_binary hh hN hM hK
    rw [chunk_binary h0 ha hu hd hsi]
    exact ⟨1+(n+m),rawComplete_le hOut.1,hOut,
      binary i hi active h0 ha hu hL hR hh k hK₁ hK₂ hK n m hN hM hP hQ hOut⟩

/-- On variable leaves a parsed replacement is supplied. All other leaves
are parsed by the header rule. No assertion about their value is used. -/
theorem splice_leaf {s : V} {piece : V → V}
    (hVar : ∀ j < EA.lh s, tag s j = 1 → ∃ n, ParsedPacket (piece j) n 1)
    (hHead : ∀ j < EA.lh s, tag s j ≠ 1 → HeadPacket (piece j) (arity s j) (tag s j))
    {i : V} (hi : i < EA.lh s) (h : arity s i = 0) :
    ∃ n, ParsedPacket (piece i) n 1 := by
  by_cases hz : tag s i = 1
  · exact hVar i hi hz
  · have hh := hHead i hi hz
    rw [h] at hh
    exact ⟨1,parsed_leaf hh⟩

/-- Replace a variable row by any parsed term packet, keeping all other
rows as single tokens with their original arity/tag. The actual emitted
raw word reparses to the original subtree sort. The internal output
count is bounded by its actual leading-one word width, not by a PA graph. -/
theorem typed_splice (s width : V) {piece : V → V} (hd : LocallyDelta0Function₁ piece)
    (hsize : ∀ j < EA.lh s, 0 < piece j ∧ piece j ≤ Exp.exp width)
    (hVar : ∀ j < EA.lh s, tag s j = 1 → ∃ n, ParsedPacket (piece j) n 1)
    (hHead : ∀ j < EA.lh s, tag s j ≠ 1 → HeadPacket (piece j) (arity s j) (tag s j)) :
    ∀ i < EA.lh s, sort s i ≠ 0 → ∃ n ≤ log (chunk s i width piece hd),
      ParsedPacket (chunk s i width piece hd) n (sort s i) := by
  intro i hi hp
  obtain ⟨n,hn,hN,_⟩ := typed_splice_induction s width hd (D := fun _ => True)
    (fun j hj _ => hsize j hj) (fun j hj _ => hHead j hj)
    (LocallyDelta0.of_definable (by definability)) (fun _ _ _ _ => trivial)
    (fun _ _ _ => True) (LocallyDelta0.of_definable (by definability))
    (fun _ hj _ h => by obtain ⟨n,hn⟩ := splice_leaf hVar hHead hj h; exact ⟨n,hn,trivial⟩)
    (by intros; trivial) (by intros; trivial) i hi trivial hp
  exact ⟨n,hn,hN⟩

/-- A selected row fits the scan even if the replacement table has
arbitrarily large entries away from the free slots of the chosen root. -/
theorem selected_size_on_free {s n root width : V} (hs : RawComplete s n)
    (hWidth : log s+1 ≤ width) {r : V → V}
    (hcap : ∀ x, FreeSlot (tokenize s (log s) n) root x → r x ≤ Exp.exp width) :
    let a := tokenize s (log s) n
    let piece := selected a root (tokenWord s (log s) n) r
    ∀ j < EA.lh a, 0 < piece j ∧ piece j ≤ Exp.exp width := by
  intro a piece j hj
  have hj' : j < n := (show EA.lh a = n from (tokenize_table ..).2) ▸ hj
  unfold piece selected
  split
  · rename_i h
    exact ⟨h.2,hcap _ ⟨j,h.1.1.1,h.1⟩⟩
  · have hw := tokenWord_bound hs.2 hj'
    exact ⟨hw.1,hw.2.trans (EA.exp_monotone_le.mpr hWidth)⟩

/-- Substitution keeps the literal header, including a binder's name. -/
theorem selected_head_name {s n : V} (hs : RawComplete s n) (root : V) (r : V → V) :
    let a := tokenize s (log s) n
    let piece := selected a root (tokenWord s (log s) n) r
    ∀ j < EA.lh a, tag a j ≠ 1 → HeadPacket (piece j) (arity a j) (tag a j) ∧
      name (tokenize (piece j) (log (piece j)) 1) 0 = name a j := by
  intro a piece j hj hn
  have hj' : j < n := (show EA.lh a = n from (tokenize_table ..).2) ▸ hj
  unfold piece
  rw [selected_nonvariable hn]
  exact tokenWord_head_name hs hj'

/-- Term parsing suffices for selected variable leaves. Closedness is
a separate requirement of the free-variable and fusion theorems. -/
theorem selected_var_on_free {s n root : V} (hs : RawComplete s n) {r : V → V}
    (hterm : ∀ x, FreeSlot (tokenize s (log s) n) root x →
      0 < r x → ∃ m, ParsedPacket (r x) m 1) :
    let a := tokenize s (log s) n
    let piece := selected a root (tokenWord s (log s) n) r
    ∀ j < EA.lh a, tag a j = 1 → ∃ m, ParsedPacket (piece j) m 1 := by
  intro a piece j hj htag
  have hA : EA.Seq a ∧ EA.lh a = n := tokenize_table _ _ _
  have hj' : j < n := hA.2 ▸ hj
  unfold piece selected
  split
  · rename_i h
    exact hterm _ ⟨j,h.1.1.1,h.1⟩ h.2
  · have h0 : arity a j = 0 := by simp [arity,hA.1,hj.not_ge,htag]
    have hh := tokenWord_head hs hj'
    change HeadPacket (tokenWord s (log s) n j) (arity a j) (tag a j) at hh
    rw [h0] at hh
    exact ⟨1,parsed_leaf hh⟩

/-- The concrete scope-aware substitution compiler preserves parsing and
sort over a complete raw source, for parsed term replacements of adequate width. -/
theorem reparse_replacementWord {s n root width : V} (hs : RawComplete s n)
    (hRoot : root < n) (hWidth : log s+1 ≤ width)
    {r : V → V} (hr : LocallyDelta0Function₁ r)
    (hcap : ∀ x, r x ≤ Exp.exp width)
    (hterm : ∀ x, 0 < r x → ∃ m, ParsedPacket (r x) m 1)
    (hSort : sort (tokenize s (log s) n) root ≠ 0) :
    let a := tokenize s (log s) n
    let w := replacementWord a root width (tokenWord s (log s) n) r (tokenWord_local s (log s) n) hr
    ∃ m ≤ log w, ParsedPacket w m (sort a root) := by
  let a := tokenize s (log s) n
  have hA : EA.Seq a ∧ EA.lh a = n := tokenize_table _ _ _
  let ht := tokenWord_local s (log s) n
  let hd := selected_local a root ht hr
  have hsize := selected_size_on_free (root := root) (r := r) hs hWidth (fun x _ => hcap x)
  have hVar := selected_var_on_free (root := root) (r := r) hs (fun x _ => hterm x)
  have hHead := selected_head_name hs root r
  exact typed_splice a width hd hsize hVar
    (fun j hj h => (hHead j hj h).1) root (hA.2.symm ▸ hRoot) hSort

end TruthLib.EATypedPrefix
