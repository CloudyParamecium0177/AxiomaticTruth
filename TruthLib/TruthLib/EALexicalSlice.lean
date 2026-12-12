import TruthLib.EALexicalSliceStep
import TruthLib.EATypedTokenEmbedding
import TruthLib.EAPaperLeafChildGraph

/-! Internally many successful tokens restricted to an actual bit substring. -/
namespace TruthLib.EAPaperLeafChildGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix TruthLib.EAStrings

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem boundary_zero (s n : V) : boundary s n 0 = 0 := by simp [boundary]

theorem boundary_succ {s n i : V} (hi : i < n) :
    boundary s n (i+1) = π₁ (lexRow s (log s) i) := by
  unfold boundary
  rw [ite_eq_right (lt_of_le_of_lt zero_le (lt_add_one i)).ne',
    add_tsub_cancel_right,lexTable_entry hi]

private theorem lexRow_cursor_pos {s n i : V} (h : RawComplete s n) (hi : i < n) :
    0 < π₁ (lexRow s (log s) i) :=
  zero_le.trans_lt (TruthLib.EALiteralSubstitution.cursor_bounds (h.2.1 i hi)).1

theorem lexRow_eq_at_boundary {s n i : V} (hs : RawComplete s n) (hi : i < n) :
    lexRow s (log s) i = lexStep s (log s) (boundary s n i) := by
  rcases eq_zero_or_pos i with rfl | hp
  · rw [boundary_zero,lexRow_zero]
  · obtain ⟨k,rfl⟩ := eq_succ_of_pos hp
    have hk := (lt_add_one k).trans hi
    rw [boundary_succ hk,lexRow_succ,ite_eq_right (lexRow_cursor_pos hs hk).ne']

theorem boundary_increases {s n i : V} (hs : RawComplete s n) (hi : i < n) :
    boundary s n i < boundary s n (i+1) ∧ boundary s n (i+1) ≤ log s := by
  rw [boundary_succ hi,lexRow_eq_at_boundary hs hi]
  have h := hs.2.1 i hi
  rw [lexRow_eq_at_boundary hs hi] at h
  exact ⟨(lexStep_advances h).1,(lexStep_advances h).2.1⟩

private theorem boundary_local (s n : V) : LocallyDelta0Function₁ (boundary s n) := by
  let f := LocallyDelta0Function.var (V := V) (0 : Fin 1)
  let c (x : V) := LocallyDelta0Function.const (k := 1) x
  exact LocallyDelta0Function.ite (LocallyDelta0.eq f (c 0)) (c 0)
    (LocallyDelta0Function.pi₁.comp₁ (LocallyDelta0Function.znth.comp₂
      (c (lexTable s (log s) n)) (LocallyDelta0Function.sub.comp₂ f (c 1))))

theorem boundary_mono {s n i j : V} (hs : RawComplete s n) (hij : i ≤ j) (hj : j ≤ n) :
    boundary s n i ≤ boundary s n j := by
  let P (y : V) := y ≤ n → i ≤ y → boundary s n i ≤ boundary s n y
  have hP : LocallyDelta0Pred P := by
    let f := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let c (x : V) := LocallyDelta0Function.const (k := 1) x
    exact (LocallyDelta0.le f (c n)).imp ((LocallyDelta0.le (c i) f).imp
      (LocallyDelta0.le (c (boundary s n i)) (boundary_local s n)))
  have hh : ∀ x, P x := by
    apply LocallyDelta0Pred.succ_induction hP
    · intro _ hi
      rw [le_zero_iff.mp hi]
    · intro x hx hxn hix
      rcases lt_or_eq_of_le hix with hlt | he
      · have hi' := lt_succ_iff_le.mp hlt
        exact (hx (le_self_add.trans hxn) hi').trans
          (boundary_increases hs ((lt_add_one _).trans_le hxn)).1.le
      · rw [he]
  exact hh j hj hij

theorem boundary_le_width {s n i : V} (hs : RawComplete s n) (hi : i ≤ n) :
    boundary s n i ≤ log s := by
  rcases eq_zero_or_pos i with rfl | hp
  · rw [boundary_zero]; exact zero_le
  obtain ⟨k,rfl⟩ := eq_succ_of_pos hp
  exact (boundary_increases hs ((lt_add_one _).trans_le hi)).2

/-- Restrict the literal packet to the interval delimited by the p-th and
q-th lexical boundary. The scanned rows are the exact originals, up to
subtracting the initial bit position from the cursor. -/
theorem cutRows {s n p q : V} (hs : RawComplete s n) (hpq : p < q) (hqn : q ≤ n) :
    let a := boundary s n p
    let b := boundary s n q
    let z := cutWord s (log s) a (b-a)
    RawComplete z (q-p) ∧ ∀ i < q-p,
      lexRow s (log s) (p+i) = ⟪a+π₁ (lexRow z (log z) i),π₂ (lexRow z (log z) i)⟫ := by
  let a := boundary s n p
  let b := boundary s n q
  let z := cutWord s (log s) a (b-a)
  let c := q-p
  have hpc : p+c=q := add_tsub_self_of_le hpq.le
  have hab : a ≤ b := boundary_mono hs hpq.le hqn
  have hac : a+(b-a)=b := add_tsub_self_of_le hab
  have hz : log z = b-a := log_block (frontField_lt _ _ _ _)
  have hEmbed : FieldEmbedding z (log z) s (log s) a :=
    hz.symm ▸ cutWord_embedding (hac.symm ▸ boundary_le_width hs hqn)
  let P (i : V) := i < c → lexRow s (log s) (p+i) =
    ⟪a+π₁ (lexRow z (log z) i),π₂ (lexRow z (log z) i)⟫ ∧ lexRow z (log z) i ≠ 0
  have hP : LocallyDelta0Pred P := by
    let x := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let C (v : V) := LocallyDelta0Function.const (k := 1) v
    let u := lexRow_local.comp₃ (C s) (C (log s)) (LocallyDelta0Function.add.comp₂ (C p) x)
    let v := lexRow_local.comp₃ (C z) (C (log z)) x
    let l := LocallyDelta0Function.add.comp₂ (C a) (LocallyDelta0Function.pi₁.comp₁ v)
    let r := LocallyDelta0Function.pi₂.comp₁ v
    exact (LocallyDelta0.lt x (C c)).imp ((LocallyDelta0.eq u
      (LocallyDelta0Function.pairing.comp₂ l r)).and (LocallyDelta0.eq v (C 0)).not)
  have grow (i : V) (hi : i < c) : p+i < q :=
    hpc ▸ add_lt_add_right hi p
  have local_step (i : V) (hi : i < c) (j : V) (hj : boundary s n (p+i) = a+j) :
      lexRow s (log s) (p+i) = ⟪a+π₁ (lexStep z (log z) j),π₂ (lexStep z (log z) j)⟫ ∧
      lexStep z (log z) j ≠ 0 := by
    have hn := (grow i hi).trans_le hqn
    have hs' := hs.2.1 _ hn
    have hbound : π₁ (lexRow s (log s) (p+i)) ≤ a+log z := by
      rw [← boundary_succ hn,hz,hac]
      exact boundary_mono hs (lt_iff_succ_le.mp (grow i hi)) hqn
    rw [lexRow_eq_at_boundary hs hn,hj] at hs' hbound ⊢
    exact hEmbed.lexStep_back hs' hbound
  have all : ∀ i, P i := by
    apply LocallyDelta0Pred.succ_induction hP
    · intro hi
      rw [lexRow_zero]
      exact local_step 0 hi 0 (by simp [a])
    · intro i ih hi
      have hi' := (lt_add_one i).trans hi
      obtain ⟨he,hn⟩ := ih hi'
      have hpz : 0 < π₁ (lexRow z (log z) i) :=
        zero_le.trans_lt (TruthLib.EALiteralSubstitution.cursor_bounds hn).1
      rw [lexRow_succ,ite_eq_right hpz.ne']
      apply local_step (i+1) hi
      rw [← add_assoc,boundary_succ ((grow i hi').trans_le hqn),he,pi₁_pair]
  have hc : 0 < c := by
    by_contra hn
    have hzero : c=0 := le_antisymm (le_of_not_gt hn) zero_le
    exact hpq.ne (by simpa only [hzero,add_zero] using hpc)
  have cl := all (c-1) (pred_lt_self_of_pos hc)
  have hlast : p+(c-1)+1=q := by rw [add_assoc,sub_add_self_of_le (pos_iff_one_le.mp hc),hpc]
  have hlastLt := (grow _ (pred_lt_self_of_pos hc)).trans_le hqn
  have hb : b = a+π₁ (lexRow z (log z) (c-1)) := by
    change boundary s n q = _
    calc
      _ = boundary s n (p+(c-1)+1) := congrArg (boundary s n) hlast.symm
      _ = _ := by rw [boundary_succ hlastLt,cl.1,pi₁_pair]
  refine ⟨⟨block_pos .., fun i hi => (all i hi).2, .inr ⟨hc,?_⟩⟩,fun i hi => (all i hi).1⟩
  change π₁ (lexRow z (log z) (c-1)) = log z
  calc
    _ = (a+π₁ (lexRow z (log z) (c-1)))-a := (add_tsub_cancel_left _ _).symm
    _ = b-a := congrArg (fun v : V => v-a) hb.symm
    _ = _ := hz.symm

/-- Extraction preserves exactly a contiguous range of typed token
rows; the offset is measured from the right. -/
theorem cutTokenEmbedding {s n p q : V} (hs : RawComplete s n) (hpq : p < q) (hqn : q ≤ n) :
    let a := boundary s n p
    let b := boundary s n q
    let z := cutWord s (log s) a (b-a)
    RawComplete z (q-p) ∧ TokenEmbedding (rawTokens z) (rawTokens s) (n-q) := by
  let z := cutWord s (log s) (boundary s n p) (boundary s n q-boundary s n p)
  let c := q-p
  let d := n-q
  have hdn : d+q=n := sub_add_self_of_le hqn
  have hpc : p+c=q := add_tsub_self_of_le hpq.le
  obtain ⟨hz,hrows⟩ := cutRows hs hpq hqn
  have hzt := rawTokens_spec hz
  have hst := rawTokens_spec hs
  refine ⟨hz,hzt.1,hst.1,?_⟩
  intro j hj
  rw [hzt.2.1] at hj
  have hjn : d+j < n := (add_lt_add_right (hj.trans_le tsub_le_self) d).trans_le hdn.le
  refine ⟨hst.2.1.symm ▸ hjn,?_⟩
  change znth (rawTokens s) (d+j) = znth (rawTokens z) j
  have hn : n-1-(d+j) = p+(c-1-j) := by
    calc
      _ = q-(1+j) := by
        rw [tsub_tsub,show (1:V)+(d+j) = d+(1+j) from by ring,
          ← hdn,add_tsub_add_eq_tsub_left]
      _ = (p+c)-(1+j) := congrArg (fun x : V => x-(1+j)) hpc.symm
      _ = p+(c-(1+j)) := by
        have hle : 1+j ≤ c := by rw [add_comm]; exact lt_iff_succ_le.mp hj
        exact add_tsub_assoc_of_le hle p
      _ = _ := congrArg (fun y : V => p+y) (tsub_tsub c 1 j).symm
  have hrow : c-1-j < c :=
    lt_of_le_of_lt tsub_le_self (pred_lt_self_of_pos (zero_le.trans_lt hj))
  rw [rawTokens_of_complete hs, rawTokens_of_complete hz, tokenize_entry hjn, tokenize_entry hj,
    hn, hrows _ hrow, pi₂_pair]

end TruthLib.EAPaperLeafChildGraph
