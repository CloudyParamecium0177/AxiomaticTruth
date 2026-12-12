import TruthLib.EAPackedLookup
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.EA.HFS.CourseOfValues
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.EA.HFS.Vec

/-! Bit-level operations for the leading-one coding of Paper III.
All widths, offsets, and bounds are internal to a model of EA. -/
namespace TruthLib.EAFieldLexer
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open Bounding
open scoped Classical

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Read the payload of an arbitrary interval, with offset measured from
the low bit. Leading zeroes are not dropped from the field's width. -/
noncomputable def slice (s off width : V) : V :=
  Classical.choose (EAStrings.packed_interval_unique s off width).exists

theorem slice_spec (s off width : V) :
    slice s off width < Exp.exp width ∧
      ∀ i < width, (i ∈ slice s off width ↔ off + i ∈ s) :=
  Classical.choose_spec (EAStrings.packed_interval_unique s off width).exists

theorem slice_eq_iff (s off width y : V) :
    y = slice s off width ↔ y < Exp.exp width ∧ ∀ i < width, (i ∈ y ↔ off + i ∈ s) := by
  constructor
  · rintro rfl
    exact slice_spec _ _ _
  · intro h
    obtain ⟨p,_,unique⟩ := EAStrings.packed_interval_unique s off width
    exact (unique _ h).trans ((unique _ (slice_spec s off width)).symm)

/-- The raw packed field reader can be used as an EA recursion
step: its graph is locally bounded and its values have an explicit
exponential bound. -/
theorem slice_local : LocallyDelta0Function (fun v : Fin 3 → V => slice (v 0) (v 1) (v 2)) where
  graph := by
    let g (i : Fin 4) := LocallyDelta0Function.var (V := V) i
    have hs : LocallyDelta0 (fun v : Fin 4 → V =>
        ∀ i < v 3, (i ∈ v 0 ↔ v 2 + i ∈ v 1)) := LocallyDelta0.of_definable (by definability)
    exact ((LocallyDelta0.lt (g 0) (LocallyDelta0Function.exp.comp₁ (g 3))).and hs).of_iff
      (fun v => by simpa [g] using (slice_eq_iff (v 1) (v 2) (v 3) (v 0)))
  bounded X := by
    refine ⟨Exp.exp X, ?_⟩
    intro v h
    exact (slice_spec _ _ _).1.le.trans (EA.exp_monotone_le.mpr (h 2))

/-- Read a field in left-to-right order, excluding the leading marker.
The caller separately checks that the requested interval fits. -/
noncomputable def frontField (s m start width : V) : V :=
  slice s (m - (start+width)) width

theorem frontField_bits {s m start width i : V} (hi : i < width) :
    i ∈ frontField s m start width ↔ (m-(start+width))+i ∈ s :=
  (slice_spec _ _ _).2 i hi

theorem frontField_lt (s m start width : V) : frontField s m start width < Exp.exp width :=
  (slice_spec _ _ _).1

theorem frontField_local :
    LocallyDelta0Function (fun v : Fin 4 → V => frontField (v 0) (v 1) (v 2) (v 3)) := by
  let g (i : Fin 4) := LocallyDelta0Function.var (V := V) i
  exact slice_local.comp₃ (g 0)
    (LocallyDelta0Function.sub.comp₂ (g 1) (LocallyDelta0Function.add.comp₂ (g 2) (g 3))) (g 3)

/-- A bit in left-to-right order is EA bit-membership at the distance
from the low bit. -/
def frontBit (s m i : V) : Prop := (m-(i+1)) ∈ s

theorem frontBit_local : LocallyDelta0 (fun v : Fin 3 → V => frontBit (v 0) (v 1) (v 2)) :=
  LocallyDelta0.of_definable (by unfold frontBit; definability)

/-- Offset of the first zero in the unary length field, with the remaining
length as a sentinel if the delimiter is missing. -/
def stop (s m start i : V) : Prop :=
  i = m-start ∨ ¬ frontBit s m (start+i)

private theorem exists_firstStop (s m start : V) :
    ∃ k ≤ m-start, stop s m start k ∧ ∀ j < k, ¬ stop s m start j := by
  have h : LocallyDelta0Pred (stop s m start) := LocallyDelta0.of_definable (by
    unfold stop frontBit
    definability)
  obtain ⟨k,hk,first⟩ := h.least_number (x := m-start) (Or.inl rfl)
  exact ⟨k,le_of_not_gt (fun hlt => first _ hlt (Or.inl rfl)),hk,first⟩

noncomputable def firstStop (s m start : V) : V :=
  Classical.choose (exists_firstStop s m start)

theorem firstStop_spec (s m start : V) :
    firstStop s m start ≤ m-start ∧
      stop s m start (firstStop s m start) ∧
      ∀ j < firstStop s m start, ¬ stop s m start j :=
  Classical.choose_spec (exists_firstStop s m start)

theorem firstStop_eq_iff (s m start k : V) :
    k = firstStop s m start ↔
       k ≤ m-start ∧ stop s m start k ∧ ∀ j < k, ¬ stop s m start j := by
  constructor
  · rintro rfl
    exact firstStop_spec _ _ _
  · intro h
    have b := firstStop_spec s m start
    exact le_antisymm (le_of_not_gt fun hl => h.2.2 _ hl b.2.1)
      (le_of_not_gt fun hl => b.2.2 _ hl h.2.1)

theorem firstStop_local :
    LocallyDelta0Function (fun v : Fin 3 → V => firstStop (v 0) (v 1) (v 2)) where
  graph := by
    have h : LocallyDelta0 (fun v : Fin 4 → V =>
        v 0 ≤ v 2-v 3 ∧ stop (v 1) (v 2) (v 3) (v 0) ∧
          ∀ j < v 0, ¬ stop (v 1) (v 2) (v 3) j) :=
      LocallyDelta0.of_definable (by unfold stop frontBit; definability)
    exact h.of_iff (fun v => firstStop_eq_iff (v 1) (v 2) (v 3) (v 0))
  bounded X := by
    refine ⟨X, ?_⟩
    intro v hv
    exact ((firstStop_spec (v 0) (v 1) (v 2)).1.trans (tsub_le_self)).trans (hv 1)

/-- The actual found delimiter is zero, and all preceding bits in that
field are one. The bound excludes the missing-delimiter sentinel. -/
theorem firstStop_delimiter {s m start : V}
    (h : firstStop s m start < m-start) :
    ¬frontBit s m (start + firstStop s m start) ∧
      ∀ j < firstStop s m start, frontBit s m (start+j) := by
  have hk := firstStop_spec s m start
  refine ⟨hk.2.1.resolve_left h.ne, ?_⟩
  intro j hj
  exact not_not.mp (fun hn => hk.2.2 _ hj (Or.inr hn))

/-- These are the three tags that carry a variable index. -/
def nameTag (t : V) : Prop := t = 1 ∨ t = 9 ∨ t = 10

/-- A tag is four bits. A name follows its tag as k ones, then a zero,
then k payload bits. A positive-width payload starts with one.
Zero means failure; success is the pair of the next bit offset and a token. -/
noncomputable def lexStep (s m start : V) : V :=
  let u := start+4
  let t := frontField s m start 4
  let k := firstStop s m u
  let v := u+k+1
  let next := v+k
  if u ≤ m ∧ t ≤ 10 then
    if nameTag t then
      if k < m-u ∧ next ≤ m ∧ (k = 0 ∨ frontBit s m v) then
        ⟪next,⟪t,frontField s m v k⟫⟫
      else 0
    else ⟪u,⟪t,0⟫⟫
  else 0

theorem lexStep_local :
    LocallyDelta0Function (fun w : Fin 3 → V => lexStep (w 0) (w 1) (w 2)) := by
  let f (i : Fin 3) := LocallyDelta0Function.var (V := V) i
  have u := LocallyDelta0Function.add.comp₂ (f 2) (LocallyDelta0Function.const 4)
  have t := frontField_local.comp (f := ![(· 0), (· 1), (· 2), fun _ => (4:V)]) (Fin.forall_fin_succ.mpr ⟨f 0,Fin.forall_fin_succ.mpr
      ⟨f 1,Fin.forall_fin_succ.mpr ⟨f 2,Fin.forall_fin_succ.mpr
        ⟨LocallyDelta0Function.const 4,finZeroElim⟩⟩⟩⟩)
  have k := firstStop_local.comp (f := ![(· 0), (· 1), (fun w => w 2+4)]) (Fin.forall_fin_succ.mpr ⟨f 0,Fin.forall_fin_succ.mpr
      ⟨f 1,Fin.forall_fin_succ.mpr ⟨u,finZeroElim⟩⟩⟩)
  have v := LocallyDelta0Function.add_one (LocallyDelta0Function.add.comp₂ u k)
  have next := LocallyDelta0Function.add.comp₂ v k
  have ht : LocallyDelta0Pred (nameTag : V → Prop) := LocallyDelta0.of_definable (by
    unfold nameTag
    definability)
  have q := frontBit_local.comp₃ (f 0) (f 1) v
  have hb := (LocallyDelta0.eq k (LocallyDelta0Function.const 0)).or q
  have hk := LocallyDelta0.lt k (LocallyDelta0Function.sub.comp₂ (f 1) u)
  have good := (LocallyDelta0.le u (f 1)).and (LocallyDelta0.le t (LocallyDelta0Function.const 10))
  have payload := frontField_local.comp (f := ![(· 0), (· 1),
      (fun w => w 2 + 4 + firstStop (w 0) (w 1) (w 2+4)+1),
      (fun w => firstStop (w 0) (w 1) (w 2+4))]) (Fin.forall_fin_succ.mpr ⟨f 0,Fin.forall_fin_succ.mpr
      ⟨f 1,Fin.forall_fin_succ.mpr ⟨v,Fin.forall_fin_succ.mpr ⟨k,finZeroElim⟩⟩⟩⟩)
  exact LocallyDelta0Function.ite good
    (LocallyDelta0Function.ite (ht.pred_comp t)
      (LocallyDelta0Function.ite (hk.and ((LocallyDelta0.le next (f 1)).and hb))
        (LocallyDelta0Function.pairing.comp₂ next (LocallyDelta0Function.pairing.comp₂ t payload))
        (LocallyDelta0Function.const 0))
      (LocallyDelta0Function.pairing.comp₂ u
        (LocallyDelta0Function.pairing.comp₂ t (LocallyDelta0Function.const 0))))
    (LocallyDelta0Function.const 0)

/-- Every output row has a common bound depending only on the raw packet
length. Its packed assembly therefore has a fixed-height bound in EA. -/
theorem lexStep_le (s m start : V) :
    lexStep s m start ≤ ⟪m,⟪10,Exp.exp m⟫⟫ := by
  unfold lexStep
  dsimp only
  split
  · rename_i h
    split
    · split
      · rename_i hv
        apply pair_le_pair hv.2.1
        apply pair_le_pair h.2
        exact (frontField_lt _ _ _ _).le.trans
          (EA.exp_monotone_le.mpr ((firstStop_spec s m (start+4)).1.trans tsub_le_self))
      · exact zero_le
    · exact pair_le_pair h.1 (pair_le_pair h.2 (zero_le))
  · exact zero_le

/-- Successful tokens advance the cursor, do not read beyond the packet,
and have a supported tag. -/
theorem lexStep_advances {s m start : V} (h : lexStep s m start ≠ 0) :
    start < π₁ (lexStep s m start) ∧ π₁ (lexStep s m start) ≤ m ∧
      π₁ (π₂ (lexStep s m start)) ≤ 10 := by
  unfold lexStep at h ⊢
  dsimp only at h ⊢
  by_cases hg : start+4 ≤ m ∧ frontField s m start 4 ≤ 10
  · simp only [ite_eq_left hg] at h ⊢
    by_cases ht : nameTag (frontField s m start 4)
    · simp only [ite_eq_left ht] at h ⊢
      let k := firstStop s m (start+4)
      by_cases hv : k < m-(start+4) ∧ (start+4+k+1)+k ≤ m ∧
        (k=0 ∨ frontBit s m (start+4+k+1))
      · simp only [k, ite_eq_left hv,pi₁_pair,pi₂_pair]
        refine ⟨?_,hv.2.1,hg.2⟩
        exact (lt_add_of_pos_right start (show (0:V) < 4 by simp)).trans_le
          (le_trans le_self_add (le_trans le_self_add le_self_add))
      · exact (h (by rw [ite_eq_right hv])).elim
    · simp only [ite_eq_right ht,pi₁_pair,pi₂_pair]
      exact ⟨lt_add_of_pos_right start (by simp),hg.1,hg.2⟩
  · exact (h (by rw [ite_eq_right hg])).elim

private theorem rawFst_local : LocallyDelta0Function₁ (fun p : V => π₁ p) := by
  have h := fstIdx_locallyDelta0.comp₁
    (LocallyDelta0Function.add_one (LocallyDelta0Function.var (V := V) (0 : Fin 1)))
  simpa [EA.fstIdx] using h

private theorem rawSnd_local : LocallyDelta0Function₁ (fun p : V => π₂ p) := by
  have h : LocallyDelta0Function₁ (EA.sndIdx : V → V) :=
    LocallyDelta0Function.of_definableBoundedFunction ⟨inferInstance,sndIdx_definable⟩
  simpa [EA.sndIdx] using h.comp₁
    (LocallyDelta0Function.add_one (LocallyDelta0Function.var (V := V) (0 : Fin 1)))

private noncomputable def scanStep (s m n table : V) : V :=
  if n = 0 then lexStep s m 0
  else let prev := π₁ (znth table (n-1))
    if prev = 0 then 0 else lexStep s m prev

private theorem scanStep_le (s m n t : V) :
    scanStep s m n t ≤ ⟪m,⟪10,Exp.exp m⟫⟫ := by
  unfold scanStep
  split
  · exact lexStep_le _ _ _
  · dsimp only
    split
    · exact zero_le
    · exact lexStep_le _ _ _

/-- EA course-of-values scan of the actual bit packet, with a genuinely
fixed-height bound on every row. Neither the raw packet nor the number of
rows is restricted to be externally standard. -/
private noncomputable def scanConstruction : CourseOfValues.Construction V 2 where
  val v n t := scanStep (v 0) (v 1) n t
  val_locallyDelta0 := by
    let p (i : Fin 4) := LocallyDelta0Function.var (V := V) i
    have prev := rawFst_local.comp₁ <| LocallyDelta0Function.znth.comp₂ (p 0)
      (LocallyDelta0Function.sub.comp₂ (p 1) (LocallyDelta0Function.const 1))
    exact LocallyDelta0Function.ite (LocallyDelta0.eq (p 1) (LocallyDelta0Function.const 0))
      (lexStep_local.comp₃ (p 2) (p 3) (LocallyDelta0Function.const 0))
      (LocallyDelta0Function.ite (LocallyDelta0.eq prev (LocallyDelta0Function.const 0))
        (LocallyDelta0Function.const 0) (lexStep_local.comp₃ (p 2) (p 3) prev))
  bound v _ := ⟪v 1,⟪10, Exp.exp (v 1)⟫⟫
  bound_monotone := by intros; exact le_rfl
  bound_locallyDelta0 := by
    let m := LocallyDelta0Function.var (V := V) (2 : Fin 3)
    exact LocallyDelta0Function.pairing.comp₂ m
      (LocallyDelta0Function.pairing.comp₂ (LocallyDelta0Function.const 10)
        (LocallyDelta0Function.exp.comp₁ m))

noncomputable def lexRow (s m n : V) : V :=
  scanConstruction.result ![s,m] n

noncomputable def lexTable (s m n : V) : V :=
  scanConstruction.table ![s,m] n

theorem lexTable_spec (s m n : V) :
    Seq (lexTable s m n) ∧ lh (lexTable s m n) = n :=
  scanConstruction.table_seq n

theorem lexTable_entry {s m n i : V} (hi : i < n) :
    znth (lexTable s m n) i = lexRow s m i :=
  scanConstruction.znth_table hi

theorem lexRow_zero (s m : V) : lexRow s m 0 = lexStep s m 0 := by
  change scanConstruction.result ![s,m] 0 = _
  rw [scanConstruction.result_eq_val (v := ![s,m]) (scanStep_le s m _ _)]
  simp [scanConstruction,scanStep]

theorem lexRow_succ (s m n : V) :
    lexRow s m (n+1) =
      if π₁ (lexRow s m n) = 0 then 0 else lexStep s m (π₁ (lexRow s m n)) := by
  change scanConstruction.result ![s,m] (n+1) = _
  rw [scanConstruction.result_eq_val (v := ![s,m]) (scanStep_le s m _ _)]
  change scanStep s m (n+1) (lexTable s m (n+1)) = _
  unfold scanStep
  have hn : n+1 ≠ 0 := (lt_of_le_of_lt zero_le (lt_add_one n)).ne.symm
  simp only [ite_eq_right hn, add_tsub_cancel_right]
  rw [lexTable_entry (lt_add_one n)]

private noncomputable def reverseTokConstruction : CourseOfValues.Construction V 2 where
  val v i _ := π₂ (znth (v 0) (v 1-1-i))
  val_locallyDelta0 := by
    let p (i : Fin 4) := LocallyDelta0Function.var (V := V) i
    exact rawSnd_local.comp₁ <| LocallyDelta0Function.znth.comp₂ (p 2)
      (LocallyDelta0Function.sub.comp₂
        (LocallyDelta0Function.sub.comp₂ (p 3) (LocallyDelta0Function.const 1)) (p 1))
  bound v _ := v 0
  bound_monotone := by intros; exact le_rfl
  bound_locallyDelta0 := LocallyDelta0Function.var 1

private theorem reverseTok_le (t n i : V) : π₂ (znth t (n-1-i)) ≤ t :=
  (pi₂_le_self _).trans (znth_le _ _)

/-- Actual lexical output in the order expected by the typed prefix
registry: token zero is rightmost, and token n−1 is leftmost. -/
noncomputable def tokenize (s m n : V) : V :=
  reverseTokConstruction.table ![lexTable s m n,n] n

theorem tokenize_table (s m n : V) : Seq (tokenize s m n) ∧ lh (tokenize s m n) = n :=
  reverseTokConstruction.table_seq n

theorem tokenize_entry {s m n i : V} (hi : i < n) :
    znth (tokenize s m n) i = π₂ (lexRow s m (n-1-i)) := by
  change znth (reverseTokConstruction.table ![lexTable s m n,n] n) i = _
  rw [reverseTokConstruction.znth_table hi,
    reverseTokConstruction.result_eq_val (v := ![lexTable s m n,n])
      (reverseTok_le (lexTable s m n) n i)]
  change π₂ (znth (lexTable s m n) (n-1-i)) = _
  have hn : 0 < n := lt_of_le_of_lt zero_le hi
  rw [lexTable_entry (lt_of_le_of_lt tsub_le_self (pred_lt_self_of_pos hn))]

/-- Successful consumption of a finite raw packet; malformed tokens cause
failure, and the end of a successful scan is exactly the packet boundary. -/
def ScanComplete (s m n : V) : Prop :=
  (∀ i < n, lexRow s m i ≠ 0) ∧
    (n = 0 ∧ m = 0 ∨ 0 < n ∧ π₁ (lexRow s m (n-1)) = m)

/-- Any complete lexical scan yields an actual sequence (including for
nonstandard n), and the entry read back by the parser is the same token. -/
theorem tokenize_complete {s m n : V} (h : ScanComplete s m n) :
    ∃ t : V, EA.Seq t ∧ EA.lh t = n ∧
      ∀ i < n, znth t i = π₂ (lexRow s m (n-1-i)) ∧ lexRow s m (n-1-i) ≠ 0 := by
  refine ⟨tokenize s m n, (tokenize_table s m n).1, (tokenize_table s m n).2, ?_⟩
  intro i hi
  have hn : 0 < n := lt_of_le_of_lt zero_le hi
  exact ⟨tokenize_entry hi,h.1 _ (lt_of_le_of_lt tsub_le_self (pred_lt_self_of_pos hn))⟩

theorem lexRow_local :
    LocallyDelta0Function (fun w : Fin 3 → V => lexRow (w 0) (w 1) (w 2)) := by
  let f (i : Fin 3) := LocallyDelta0Function.var (V := V) i
  have h := (scanConstruction (V := V)).result_locallyDelta0
  exact h.comp (f := ![(· 2),(· 0),(· 1)]) (Fin.forall_fin_succ.mpr
    ⟨f 2,Fin.forall_fin_succ.mpr ⟨f 0,Fin.forall_fin_succ.mpr ⟨f 1,finZeroElim⟩⟩⟩)

theorem complete_count_le {s m n : V} (h : ScanComplete s m n) : n ≤ m := by
  have hP : LocallyDelta0Pred (fun i : V => i < n → i < π₁ (lexRow s m i)) := by
    let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let sn := LocallyDelta0Function.const (k := 1) n
    have lr := lexRow_local.comp₃ (LocallyDelta0Function.const s)
      (LocallyDelta0Function.const m) i
    exact (LocallyDelta0.lt i sn).imp (LocallyDelta0.lt i (rawFst_local.comp₁ lr))
  have hb : (0 : V) < n → 0 < π₁ (lexRow s m 0) := by
    intro hz
    have hf := h.1 _ hz
    rw [lexRow_zero] at hf ⊢
    exact (lexStep_advances hf).1
  have hs (i : V) (ih : i < n → i < π₁ (lexRow s m i)) :
      i+1 < n → i+1 < π₁ (lexRow s m (i+1)) := by
    intro hi
    have hf := h.1 _ hi
    have ih' := ih ((lt_add_one _).trans hi)
    have hp : π₁ (lexRow s m i) ≠ 0 := (lt_of_le_of_lt zero_le ih').ne.symm
    rw [lexRow_succ,ite_eq_right hp] at hf ⊢
    exact (lt_iff_succ_le.mp ih').trans_lt (lexStep_advances hf).1
  have hall := LocallyDelta0Pred.succ_induction hP hb hs
  rcases h.2 with ⟨rfl,rfl⟩ | ⟨hn,hm⟩
  · exact le_rfl
  · have hv := hall (n-1) (pred_lt_self_of_pos hn)
    rw [hm] at hv
    obtain ⟨i,rfl⟩ := eq_succ_of_pos hn
    rw [add_tsub_cancel_right] at hv
    exact lt_iff_succ_le.mp hv

private theorem lexStep_at_end (s m : V) : lexStep s m m = 0 := by
  unfold lexStep
  dsimp only
  exact ite_eq_right (fun h => (lt_add_of_pos_right m (by simp : (0 : V) < 4)).not_ge h.1)

private theorem lexRow_after_complete {s m n : V} (h : ScanComplete s m n) :
    lexRow s m n = 0 := by
  rcases h.2 with ⟨rfl,rfl⟩ | ⟨hn,hm⟩
  · rw [lexRow_zero, lexStep_at_end]
  · obtain ⟨k,rfl⟩ := eq_succ_of_pos hn
    rw [add_tsub_cancel_right] at hm
    rw [lexRow_succ,hm]
    split
    · rfl
    · exact lexStep_at_end s m

theorem complete_count_unique {s m n q : V}
    (hn : ScanComplete s m n) (hq : ScanComplete s m q) : n = q :=
  le_antisymm (le_of_not_gt fun hlt => hn.1 _ hlt (lexRow_after_complete hq))
    (le_of_not_gt fun hlt => hq.1 _ hlt (lexRow_after_complete hn))

theorem tokenize_local :
    LocallyDelta0Function (fun w : Fin 3 → V => tokenize (w 0) (w 1) (w 2)) := by
  let f (i : Fin 3) := LocallyDelta0Function.var (V := V) i
  have h := (scanConstruction (V := V)).table_locallyDelta0.comp
    (f := ![(· 2),(· 0),(· 1)]) (Fin.forall_fin_succ.mpr
      ⟨f 2,Fin.forall_fin_succ.mpr ⟨f 0,Fin.forall_fin_succ.mpr ⟨f 1,finZeroElim⟩⟩⟩)
  exact (reverseTokConstruction (V := V)).table_locallyDelta0.comp
    (f := ![(· 2),(fun w => lexTable (w 0) (w 1) (w 2)),(· 2)]) (Fin.forall_fin_succ.mpr
      ⟨f 2,Fin.forall_fin_succ.mpr ⟨h,Fin.forall_fin_succ.mpr ⟨f 2,finZeroElim⟩⟩⟩)

theorem scanComplete_local :
    LocallyDelta0 (fun w : Fin 3 → V => ScanComplete (w 0) (w 1) (w 2)) := by
  let f (i : Fin 3) := LocallyDelta0Function.var (V := V) i
  let g (i : Fin 4) := LocallyDelta0Function.var (V := V) i
  have rows := LocallyDelta0.ball_lt_function (f 2)
    (LocallyDelta0.eq (lexRow_local.comp₃ (g 1) (g 2) (g 0)) (LocallyDelta0Function.const 0)).not
  have zero := LocallyDelta0Function.const (k := 3) (0 : V)
  have bd := LocallyDelta0Function.sub.comp₂ (f 2) (LocallyDelta0Function.const 1)
  have cursor := rawFst_local.comp₁ (lexRow_local.comp₃ (f 0) (f 1) bd)
  exact rows.and (((LocallyDelta0.eq (f 2) zero).and (LocallyDelta0.eq (f 1) zero)).or
    ((LocallyDelta0.lt zero (f 2)).and (LocallyDelta0.eq cursor (f 1))))

theorem packetWidth_le (s : V) : log s ≤ s := by
  by_cases h : 0 < s
  · exact (EA.lt_exp _).le.trans (exp_log_le_self h)
  · have h' : s = 0 := le_antisymm (le_of_not_gt h) zero_le
    simp [h']

theorem packetWidth_local : LocallyDelta0Function₁ (log : V → V) where
  graph := LocallyDelta0.of_definable log_definable
  bounded X := ⟨X,fun v h => (packetWidth_le (v 0)).trans (h 0)⟩

/-- Every accepted raw input is a positive leading-one packet; the token
count is bounded by the payload bit width. -/
def RawComplete (s n : V) : Prop := 0 < s ∧ ScanComplete s (log s) n

theorem rawComplete_local : LocallyDelta0Rel (RawComplete (V := V)) := by
  let f (i : Fin 2) := LocallyDelta0Function.var (V := V) i
  exact (LocallyDelta0.lt (LocallyDelta0Function.const 0) (f 0)).and
    (scanComplete_local.comp₃ (f 0) (packetWidth_local.comp₁ (f 0)) (f 1))

theorem rawComplete_le {s n : V} (h : RawComplete s n) : n ≤ log s := complete_count_le h.2

noncomputable def rawTokens (s : V) : V :=
  if h : ∃ n, RawComplete s n then tokenize s (log s) (Classical.choose h) else 0

theorem rawTokens_of_complete {s n : V} (h : RawComplete s n) :
    rawTokens s = tokenize s (log s) n := by
  have hex : ∃ k, RawComplete s k := ⟨n,h⟩
  rw [rawTokens,dite_eq_left hex,complete_count_unique (Classical.choose_spec hex).2 h.2]

theorem rawTokens_spec {s n : V} (h : RawComplete s n) :
    EA.Seq (rawTokens s) ∧ EA.lh (rawTokens s) = n ∧
      ∀ j < n, znth (rawTokens s) j = π₂ (lexRow s (log s) (n-1-j)) := by
  rw [rawTokens_of_complete h]
  exact ⟨(tokenize_table s (log s) n).1,(tokenize_table s (log s) n).2,
    fun _ hj => tokenize_entry hj⟩

/-- A proposed table that follows the actual scanner's row equation has
the unique scanner output at every internal row. -/
theorem lexTable_rows_unique (s m n t : V)
    (rows : ∀ i < n, znth t i =
      if i = 0 then lexStep s m 0
      else if π₁ (znth t (i-1)) = 0 then 0 else lexStep s m (π₁ (znth t (i-1)))) :
    ∀ i < n, znth t i = lexRow s m i := by
  have hP : LocallyDelta0Pred (fun i : V => i < n → znth t i = lexRow s m i) := by
    let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    have ht := LocallyDelta0Function.znth.comp₂ (LocallyDelta0Function.const t) i
    have hl := lexRow_local.comp₃ (LocallyDelta0Function.const s)
      (LocallyDelta0Function.const m) i
    exact (LocallyDelta0.lt i (LocallyDelta0Function.const n)).imp (LocallyDelta0.eq ht hl)
  apply LocallyDelta0Pred.succ_induction hP
  · intro hz
    rw [rows _ hz, lexRow_zero, ite_eq_left rfl]
  · intro i ih hs
    have jne : i+1 ≠ 0 := (lt_of_le_of_lt zero_le (lt_add_one i)).ne.symm
    rw [rows _ hs, ite_eq_right jne, add_tsub_cancel_right, ih ((lt_add_one i).trans hs), lexRow_succ]

/-- Equality of internal coded sequences, checked on all their rows. -/
theorem seq_eq_of_entries {a b : V} (ha : EA.Seq a) (hb : EA.Seq b)
    (hl : EA.lh a = EA.lh b) (h : ∀ i < EA.lh a, EA.znth a i = EA.znth b i) : a = b := by
  apply ha.eq_of_eq_of_subset hb hl
  apply EA.subset_pair
  intro i x hx
  have hi := ha.lt_lh_of_mem hx
  have hi' : i < EA.lh b := hl ▸ hi
  obtain ⟨y,hy⟩ := hb.exists hi'
  have he : x = y := (ha.znth_eq_of_mem hx).symm.trans ((h i hi).trans (hb.znth_eq_of_mem hy))
  rwa [he]

theorem lexTable_rows (s m n : V) :
    ∀ i < n, znth (lexTable s m n) i =
      if i = 0 then lexStep s m 0
      else if π₁ (znth (lexTable s m n) (i-1)) = 0 then 0
        else lexStep s m (π₁ (znth (lexTable s m n) (i-1))) := by
  intro i hi
  rw [lexTable_entry hi]
  by_cases hz : i=0
  · subst i
    rw [lexRow_zero, ite_eq_left rfl]
  · have hp : 0 < i := pos_iff_ne_zero.mpr hz
    obtain ⟨j,rfl⟩ := eq_succ_of_pos hp
    rw [ite_eq_right hz, add_tsub_cancel_right,
      lexTable_entry ((lt_add_one j).trans hi), lexRow_succ]

end TruthLib.EAFieldLexer
