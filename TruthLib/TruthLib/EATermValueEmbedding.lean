import TruthLib.EATypedTokenEmbedding
import TruthLib.EATypedTermValues
import TruthLib.EACanonicalRank

namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem typedVal_loc :
    LocallyDelta0Function (fun v : Fin 3 → V => EATypedTermValues.value (v 0) (v 1) (v 2)) := by
  exact (EATermValues.value_locallyDelta0 (EATypedTermValues.ops (V := V))).retraction
    (![0,1,1,2] : Fin 4 → Fin 3)

private theorem leaf_tag_cases {s i : V} (h : arity s i=0) : tag s i = 0 ∨ tag s i=1 := by
  have h01 : tag s i ≤ 1 := by
    simp only [arity] at h
    split at h
    · simp at h
    split at h
    · simp at h
    split at h
    · assumption
    · split at h
      · simp at h
      · split at h <;> simp at h
  rcases lt_or_eq_of_le h01 with hl | he
  · exact Or.inl (lt_one_iff_eq_zero.mp hl)
  · exact Or.inr he

private theorem unary_term {s i : V} (hs : sort s i=1) (h : arity s i=1) (hi : 0 < i) :
    tag s i = 2 ∧ sort s (left s i) = 1 := by
  rw [sort_recur] at hs
  by_cases ht : tag s i=2
  · refine ⟨ht,?_⟩
    by_contra hn
    simp [sortStep,h,hi.ne',ht,hn] at hs
  · by_cases hl : sort s (left s i)=2 <;>
      simp [sortStep,h,hi.ne',ht,hl] at hs

private theorem binary_term {s i : V} (hs : sort s i=1) (h : arity s i=2) (hi : 0 < i)
    (he : 1 < endpoint s (left s i)) :
    (tag s i = 3 ∨ tag s i=4) ∧ sort s (left s i) = 1 ∧ sort s (right s i) = 1 := by
  rw [sort_recur] at hs
  by_cases ht : tag s i = 3 ∨ tag s i=4 ∨ tag s i=5
  · by_cases hC : sort s (left s i)=1 ∧ sort s (right s i)=1
    · refine ⟨?_,hC⟩
      rcases ht with ht | ht | ht
      · exact Or.inl ht
      · exact Or.inr ht
      · simp [sortStep,h,hi.ne',he,ht,hC] at hs
    · simp [sortStep,h,hi.ne',he,ht,hC] at hs
  · by_cases hC : sort s (left s i)=2 ∧ sort s (right s i)=2 <;>
      simp [sortStep,h,hi.ne',he,ht,hC] at hs

/-- The EA value scan is invariant under an actual typed lexical window.
The induction predicate is locally Δ₀ because the two bounded tables
are elementary; no PA or truth-language induction is involved. -/
theorem TokenEmbedding.termValue_typed {s t d : V} (h : TokenEmbedding s t d) (e : V) :
    ∀ i < EA.lh s, sort s i = 1 →
      EATypedTermValues.value t e (d+i) = EATypedTermValues.value s e i := by
  let v := LocallyDelta0Function.var (V := V) (0 : Fin 1)
  let c (a : V) := LocallyDelta0Function.const (k := 1) a
  let sh := LocallyDelta0Function.add.comp₂ (c d) v
  have hP : LocallyDelta0Pred fun i : V => i < EA.lh s → sort s i = 1 →
      EATypedTermValues.value t e (d+i) = EATypedTermValues.value s e i := by
    exact (LocallyDelta0.lt v (c (EA.lh s))).imp ((LocallyDelta0.eq
      (sort_locallyDelta0.comp₂ (c s) v) (c 1)).imp
      (LocallyDelta0.eq (LocallyDelta0Function.comp₃ (g := EATypedTermValues.value (V := V)) typedVal_loc (c t) (c e) sh) (LocallyDelta0Function.comp₃ (g := EATypedTermValues.value (V := V)) typedVal_loc (c s) (c e) v)))
  apply LocallyDelta0Pred.order_induction hP
  intro i ih hi hs
  have ht := h.tag_eq hi
  have hs0 : sort s i ≠ 0 := by rw [hs]; simp
  rcases sort_branch hs0 with h0 | h1 | h2
  · rcases leaf_tag_cases h0 with he | he
    · rw [EATypedTermValues.value_zero (ht.trans he),EATypedTermValues.value_zero he]
    · have hn : name t (d+i) = name s i := by unfold name; rw [(h.2.2 i hi).2]
      rw [EATypedTermValues.value_var (ht.trans he),EATypedTermValues.value_var he,hn]
  · obtain ⟨hi0,ha,_⟩ := h1
    obtain ⟨htag,hchild⟩ := unary_term hs ha hi0
    have hp : 0 < d+i := zero_le.trans_lt (lt_add_of_pos_right d hi0)
    have hSL : left t (d+i) = d+left s i :=
      add_tsub_assoc_of_le (pos_iff_one_le.mp hi0) d
    rw [EATypedTermValues.value_succ (ht.trans htag) hp,EATypedTermValues.value_succ htag hi0,
      hSL, ih _ (left_lt hi0) ((left_lt hi0).trans hi) hchild]
  · obtain ⟨hi0,ha,he,_,_⟩ := h2
    obtain ⟨htag,hl,hr⟩ := binary_term hs ha hi0 he
    have hp : 0 < d+i := zero_le.trans_lt (lt_add_of_pos_right d hi0)
    have hSL : left t (d+i) = d+left s i :=
      add_tsub_assoc_of_le (pos_iff_one_le.mp hi0) d
    have hE : endpoint t (left t (d+i)) = d+endpoint s (left s i) := by
      rw [hSL,(h.subtree _ ((left_lt hi0).trans hi) (by rw [hl]; simp)).2]
    have hEt : 1 < endpoint t (left t (d+i)) := by rw [hE]; exact he.trans_le le_add_self
    have hSR : right t (d+i) = d+right s i := by
      unfold right
      rw [hE,add_tsub_assoc_of_le,← one_add_one_eq_two]
      simpa only [one_add_one_eq_two] using (lt_iff_succ_le.mp he)
    have hLv := ih _ (left_lt hi0) ((left_lt hi0).trans hi) hl
    have hRv := ih _ (right_lt hi0 he) ((right_lt hi0 he).trans hi) hr
    rcases htag with h3 | h4
    · rw [EATypedTermValues.value_add (ht.trans h3) hp hEt, EATypedTermValues.value_add h3 hi0 he,
        hSL,hSR,hLv,hRv]
    · rw [EATypedTermValues.value_mul (ht.trans h4) hp hEt, EATypedTermValues.value_mul h4 hi0 he,
        hSL,hSR,hLv,hRv]


/-- Values depend only on the actual free support of the term. This
allows dense environments reconstructed from canonical compressed lists
to be substituted for arbitrary dense environments. -/
theorem termValue_congr_env (s e f : V) :
    ∀ i, sort s i = 1 → (∀ x, FreeSlot s i x → EA.znth e x = EA.znth f x) →
      EATypedTermValues.value s e i = EATypedTermValues.value s f i := by
  have hP : LocallyDelta0Pred fun i : V => sort s i=1 →
      (∀ x ≤ s, FreeSlot s i x → EA.znth e x = EA.znth f x) →
      EATypedTermValues.value s e i = EATypedTermValues.value s f i := by
    let v := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let c (a : V) := LocallyDelta0Function.const (k := 1) a
    let c' (a : V) := LocallyDelta0Function.const (k := 2) a
    let x := LocallyDelta0Function.var (V := V) (0 : Fin 2)
    let i := LocallyDelta0Function.var (V := V) (1 : Fin 2)
    have hEq := LocallyDelta0.eq
      (LocallyDelta0Function.znth.comp₂ (c' e) x)
      (LocallyDelta0Function.znth.comp₂ (c' f) x)
    have guard := LocallyDelta0.ball_le_function (c s) ((freeSlot_comp (c' s) i x).imp hEq)
    exact (LocallyDelta0.eq (sort_locallyDelta0.comp₂ (c s) v) (c 1)).imp
      (guard.imp (LocallyDelta0.eq
        (LocallyDelta0Function.comp₃ (g := EATypedTermValues.value (V := V)) typedVal_loc (c s) (c e) v)
        (LocallyDelta0Function.comp₃ (g := EATypedTermValues.value (V := V)) typedVal_loc (c s) (c f) v)))
  have eq (i : V) (hs : sort s i=1) (h : ∀ x ≤ s, FreeSlot s i x → EA.znth e x = EA.znth f x) :
      EATypedTermValues.value s e i = EATypedTermValues.value s f i := by
    revert i
    apply LocallyDelta0Pred.order_induction hP
    intro i ih hs h
    have hs0 : sort s i ≠ 0 := by rw [hs]; simp
    rcases sort_branch hs0 with h0 | h1 | h2
    · rcases leaf_tag_cases h0 with he | he
      · rw [EATypedTermValues.value_zero he,EATypedTermValues.value_zero he]
      · have hx : FreeSlot s i (name s i) := ⟨i,le_rfl,(freeOcc_leaf h0).mpr ⟨rfl,he,rfl⟩⟩
        rw [EATypedTermValues.value_var he,EATypedTermValues.value_var he]
        exact h _ (TruthLib.EACanonicalRank.freeSlot_le hx) hx
    · obtain ⟨hi,ha,_⟩ := h1
      obtain ⟨htag,hchild⟩ := unary_term hs ha hi
      have hc : ∀ x ≤ s, FreeSlot s (left s i) x → EA.znth e x = EA.znth f x := by
        intro x hx hfree
        obtain ⟨j,hj,hj'⟩ := hfree
        have ht1 : tag s i ≠ 1 := by rw [htag]; simp
        apply h x hx
        exact ⟨j,hj.trans (left_lt hi).le,(freeOcc_unary hi ha ht1).mpr
          ⟨hj',by simp [BindsAt,htag]⟩⟩
      rw [EATypedTermValues.value_succ htag hi,EATypedTermValues.value_succ htag hi,
        ih _ (left_lt hi) hchild hc]
    · obtain ⟨hi,ha,he,hnL,hnR⟩ := h2
      obtain ⟨htag,hl,hr⟩ := binary_term hs ha hi he
      have ht1 : tag s i ≠ 1 := by rcases htag with heq | heq <;> simp [heq]
      have hb (x : V) : ¬ BindsAt s i x := by rcases htag with heq | heq <;> simp [BindsAt,heq]
      have hcL : ∀ x ≤ s, FreeSlot s (left s i) x → EA.znth e x = EA.znth f x := by
        intro x hx hfree
        obtain ⟨j,hj,hj'⟩ := hfree
        apply h x hx
        exact ⟨j,hj.trans (left_lt hi).le,(freeOcc_binary hi ha he ht1 (hb x) hnL hnR).mpr (.inl hj')⟩
      have hcR : ∀ x ≤ s, FreeSlot s (right s i) x → EA.znth e x = EA.znth f x := by
        intro x hx hfree
        obtain ⟨j,hj,hj'⟩ := hfree
        apply h x hx
        exact ⟨j,hj.trans (right_lt hi he).le,(freeOcc_binary hi ha he ht1 (hb x) hnL hnR).mpr (.inr hj')⟩
      rcases htag with h3 | h4
      · rw [EATypedTermValues.value_add h3 hi he,EATypedTermValues.value_add h3 hi he,
          ih _ (left_lt hi) hl hcL,ih _ (right_lt hi he) hr hcR]
      · rw [EATypedTermValues.value_mul h4 hi he,EATypedTermValues.value_mul h4 hi he,
          ih _ (left_lt hi) hl hcL,ih _ (right_lt hi he) hr hcR]
  exact fun i hs h => eq i hs (fun x _ hx => h x hx)


/-- Reading a term from its canonical compressed free-value list (inflated
at actual variable names) gives the exact same model value. -/
theorem termValue_canonical {s i mask a e : V} (hs : sort s i = 1)
    (hmask : ∀ x, x ∈ mask ↔ FreeSlot s i x)
    (ha : ∀ x < s+1, x ∈ mask →
      EA.znth a (TruthLib.EACanonicalRank.rankBefore mask x) = EA.znth e x) :
    EATypedTermValues.value s (TruthLib.EACanonicalRank.inflate mask (s+1) a) i =
      EATypedTermValues.value s e i := by
  apply termValue_congr_env _ _ _ _ hs
  intro x hx
  have hlt : x < s+1 := lt_succ_iff_le.mpr (TruthLib.EACanonicalRank.freeSlot_le hx)
  have hm := (hmask x).mpr hx
  rw [TruthLib.EACanonicalRank.inflate_lookup hlt,ite_eq_left hm]
  exact ha x hlt hm

end TruthLib.EATypedPrefix
