import TruthLib.EAPaperInstanceGraph
import TruthLib.EACanonicalRank
/-! A fixed graph for canonical simultaneous numeral closing. -/
set_option linter.unusedSimpArgs false
namespace TruthLib.EAPaperInstanceGraphClosing
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAPaperLeafChildGraph EAWordScan
open EACanonicalRank EAPaperInstanceGraph EASuccessorNumeral
open scoped Classical
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private noncomputable def rankTableMaker (mask : V) : CourseOfValues.Construction V 0 where
  val _ i _ := rankBefore mask i
  bound _ i := i
  val_locallyDelta0 := rankBefore_local.comp₂ (.const mask) (.var 1)
  bound_locallyDelta0 := .var 0
  bound_monotone := fun _ _ _ h => h

private theorem rank_table (mask n : V) : ∃ T : V,
    EA.Seq T ∧ EA.lh T=n ∧ ∀ i<n, znth T i=rankBefore mask i := by
  let c := rankTableMaker mask
  refine ⟨c.table ![] n,(c.table_seq n).1,(c.table_seq n).2,?_⟩
  intro i hi
  exact (c.znth_table hi).trans (c.result_eq_val (rankBefore_le mask i))

def rankGraph : ArithmeticSemisentence 3 :=
  “z m n. ∃ T, !seqDef T ∧ !lhDef (n+1) T ∧ !znthDef z T n ∧ !znthDef 0 T 0 ∧
    ∀ i < n, ∃ a, ∃ b, !znthDef a T i ∧ !znthDef b T (i+1) ∧
      ((!bitDef i m ∧ b=a+1) ∨ (¬!bitDef i m ∧ b=a))”

private theorem bitIf (m i a b : V) :
    ((i∈m ∧ b=a+1) ∨ (¬i∈m ∧ b=a)) ↔ b=(if i∈m then a+1 else a) := by
  by_cases h : i ∈ m <;> simp [h]

theorem rankGraph_spec (v : Fin 3 → V) :
    (V ⊧/v rankGraph) ↔ v 0=rankBefore (v 1) (v 2) := by
  have hr : (V ⊧/v rankGraph) ↔ ∃ T : V, EA.Seq T ∧ EA.lh T=v 2+1 ∧
     znth T (v 2)=v 0 ∧ znth T 0=0 ∧ ∀ i<v 2, znth T (i+1)=
       (if i∈v 1 then znth T i+1 else znth T i) := by
    simp [rankGraph,EA.seq_defined.iff,EA.lh_defined.iff,EA.znth_defined.iff,EA.bit_defined.iff,bitIf]
    constructor <;> rintro ⟨T,hseq,hl,hz,h0,hs⟩ <;> exact ⟨T,hseq,hl.symm,hz.symm,h0.symm,hs⟩
  rw [hr]
  constructor
  · rintro ⟨T,_,_,hz,h0,hs⟩
    let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    have hP : LocallyDelta0Pred (fun i : V => i≤v 2 → znth T i=rankBefore (v 1) i) :=
      (LocallyDelta0.le i (.const _)).imp (LocallyDelta0.eq
        (LocallyDelta0Function.znth.comp₂ (.const _) i) (rankBefore_local.comp₂ (.const _) i))
    have h0' : (0:V) ≤ v 2 → znth T 0=rankBefore (v 1) 0 := by simp [h0]
    have hx := LocallyDelta0Pred.succ_induction hP h0' (fun i ih hi => by
      have hi' := lt_iff_succ_le.mpr hi
      rw [hs i hi',rankBefore_succ,ih hi'.le])
    exact hz.symm.trans (hx _ le_rfl)
  · intro hz
    obtain ⟨T,hs,hl,ht⟩ := rank_table (v 1) (v 2+1)
    refine ⟨T,hs,hl,(ht _ (lt_add_one _)).trans hz.symm,?_,?_⟩
    · rw [ht _ (zero_le.trans_lt (lt_add_one _)),rankBefore_zero]
    · intro i hi
      rw [ht _ (by simpa using hi : i+1<v 2+1),ht _ (hi.trans (lt_add_one _)),rankBefore_succ]

def maskGraph : ArithmeticSemisentence 3 :=
  “m t d. ∀ x, !bitDef x m ↔ ∃ i ≤ d, !freeOccurrenceGraph t d i x”

theorem maskGraph_spec (v : Fin 3 → V) :
    (V ⊧/v maskGraph) ↔ ∀ x : V, x ∈ v 0 ↔ FreeSlot (v 1) (v 2) x := by
  simp [maskGraph,EA.bit_defined.iff,freeOccurrenceGraph_spec,FreeSlot]

noncomputable def maskOf (t d : V) : V := Classical.choose (actual_free_domain t d).exists
theorem maskOf_iff (t d x : V) : x ∈ maskOf t d ↔ FreeSlot t d x :=
  (Classical.choose_spec (actual_free_domain t d).exists).2 x

theorem maskGraph_eq (v : Fin 3 → V) :
    (V ⊧/v maskGraph) ↔ v 0=maskOf (v 1) (v 2) := by
  rw [maskGraph_spec]
  exact ⟨fun h => EA.mem_ext (fun x => (h x).trans (maskOf_iff _ _ x).symm),
    fun h x => h ▸ maskOf_iff _ _ x⟩

/-- The value list follows the rank of the free name; lookup is never
based on lexical occurrence order. -/
noncomputable def replacements (m a x : V) : V := numeralWord (znth a (rankBefore m x))

theorem replacements_local (m a : V) : LocallyDelta0Function₁ (replacements m a) :=
  numeralWord_local.comp₁ (LocallyDelta0Function.znth.comp₂ (.const a)
     (rankBefore_local.comp₂ (.const m) (.var 0)))

noncomputable def piece (s n d m a i : V) : V :=
  selected (rawTokens s) d (tokenWord s (log s) n) (replacements m a) i

theorem piece_local (s n d m a : V) : LocallyDelta0Function₁ (piece s n d m a) :=
  selected_local _ _ (tokenWord_local ..) (replacements_local m a)

def pieceGraph : ArithmeticSemisentence 7 :=
  “z s n d m a i. ∃ t, ∃ x, ∃ k, ∃ b, ∃ q,
    !rawTokensGraph t s ∧ !nameGraph x t i ∧ !rankGraph k m x ∧ !znthDef b a k ∧ !logDef q s ∧
    ((!freeOccurrenceGraph t d i x ∧ !numeralWordGraph z b) ∨
      (¬!freeOccurrenceGraph t d i x ∧ !tokenGraph z s q n i))”

theorem pieceGraph_spec (v : Fin 7 → V) :
    (V ⊧/v pieceGraph) ↔ v 0=piece (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  by_cases h : FreeOcc (rawTokens (v 1)) (v 3) (v 6) (name (rawTokens (v 1)) (v 6)) <;>
    simp [pieceGraph,rawTokensGraph_spec,nameGraph_spec,rankGraph_spec,EA.znth_defined.iff,
      log_defined.iff,freeOccurrenceGraph_spec,numeralWordGraph_spec,tokenGraph_spec,
      piece,selected,replacements,numeralWord_pos,h]

noncomputable def width (s a : V) : V := (log s+1)+(4*(a+1)+1)
theorem piece_bounds {s n : V} (hs : RawComplete s n) (d m a : V) {i : V} (hi : i<n) :
    0 < piece s n d m a i ∧ piece s n d m a i ≤ Exp.exp (width s a) := by
  unfold piece selected
  split
  · unfold replacements
    refine ⟨numeralWord_pos _, (numeralWord_bound _).le.trans (EA.exp_monotone_le.mpr ?_)⟩
    exact (add_le_add_left (Arithmetic.mul_le_mul_left (a := (4:V))
      (add_le_add_left (EA.znth_le a _) (1:V))) (1:V)).trans le_add_self
  · obtain ⟨hp,hb⟩ := tokenWord_bound hs.2 hi
    exact ⟨hp,hb.trans (EA.exp_monotone_le.mpr le_self_add)⟩

noncomputable def out (s n d m a i : V) : V :=
  scan (width s a) (piece s n d m a) (piece_local s n d m a) i

theorem out_table (s n d x w k : V) :
    ∃ T : V, EA.Seq T ∧ EA.lh T=k ∧ ∀ i<k, znth T i=out s n d x w i :=
  scan_table _ _ _ _

def outGraph : ArithmeticSemisentence 6 :=
  “z s n d x w. ∃ T, !seqDef T ∧ !lhDef (d+1) T ∧ !znthDef z T d ∧
    (∀ i < d+1, ∃ p, ∃ a, !pieceGraph p s n d x w i ∧ !znthDef a T i ∧
      ((i=0 → a=p) ∧ (i≠0 → ∃ j, ∃ q, !subDef j i 1 ∧ !znthDef q T j ∧ !appendGraph.val a p q)))”

def TableRows (s n d x w T : V) : Prop :=
  ∀ i < d+1, (i=0 → znth T i=piece s n d x w i) ∧
    (i≠0 → 0 < piece s n d x w i ∧ 0 < znth T (i-1) ∧
       znth T i=append (piece s n d x w i) (znth T (i-1)))

theorem outGraph_read (v : Fin 6 → V) :
    (V ⊧/v outGraph) ↔ ∃ T : V, EA.Seq T ∧ EA.lh T=v 3+1 ∧ znth T (v 3)=v 0 ∧
      TableRows (v 1) (v 2) (v 3) (v 4) (v 5) T := by
  simp [outGraph,EA.seq_defined.iff,EA.lh_defined.iff,EA.znth_defined.iff,pieceGraph_spec,
    sub_defined.iff,TableRows,eq_comm]


private theorem rows_unique {s n d x w T U : V} (hT : TableRows s n d x w T)
    (hU : TableRows s n d x w U) : ∀ i, i<d+1 → znth T i=znth U i := by
  let v := LocallyDelta0Function.var (V := V) (0 : Fin 1)
  have hP : LocallyDelta0Pred (fun i : V => i<d+1 → znth T i=znth U i) :=
    (LocallyDelta0.lt v (.const _)).imp
      (LocallyDelta0.eq (LocallyDelta0Function.znth.comp₂ (.const T) v)
         (LocallyDelta0Function.znth.comp₂ (.const U) v))
  apply LocallyDelta0Pred.succ_induction hP
  · intro h
    exact ((hT _ h).1 rfl).trans ((hU _ h).1 rfl).symm
  · intro i ih h
    have hn : i+1 ≠ 0 := (zero_le.trans_lt (lt_add_one i)).ne.symm
    rw [((hT _ h).2 hn).2.2, ((hU _ h).2 hn).2.2,add_tsub_cancel_right,
      ih ((lt_add_one i).trans h)]

private theorem out_has_rows {s n d : V} (hs : RawComplete s n) (hd : d<n) (x w : V) :
    ∃ T : V, EA.Seq T ∧ EA.lh T=d+1 ∧
      (∀ j<d+1, znth T j=out s n d x w j) ∧ TableRows s n d x w T := by
  obtain ⟨T,hseq,hl,hr⟩ := out_table s n d x w (d+1)
  refine ⟨T,hseq,hl,hr,?_⟩
  intro i hi
  have hi' := (lt_succ_iff_le.mp hi).trans_lt hd
  constructor
  · rintro rfl
    exact (hr _ hi).trans (scan_zero (width s w) (piece s n d x w) (piece_local s n d x w)
        (piece_bounds hs d x w hi'))
  · intro hz
    have hp := pos_iff_ne_zero.mpr hz
    obtain ⟨k,rfl⟩ := eq_succ_of_pos hp
    have hprev := (lt_add_one k).trans hi
    have hb := piece_bounds hs d x w hi'
    rw [add_tsub_cancel_right,hr _ hprev,hr _ hi]
    exact ⟨hb.1,scan_pos _ _ _ _,scan_succ _ _ _ _ hb⟩

theorem outGraph_spec (v : Fin 6 → V) (hs : RawComplete (v 1) (v 2)) (hd : v 3<v 2) :
    (V ⊧/v outGraph) ↔ v 0=out (v 1) (v 2) (v 3) (v 4) (v 5) (v 3) := by
  obtain ⟨U,hseq,hl,hr,hU⟩ := out_has_rows hs hd (v 4) (v 5)
  rw [outGraph_read]
  constructor
  · rintro ⟨T,_,_,hv,hT⟩
    exact hv.symm.trans ((rows_unique hT hU _ (lt_add_one _)).trans (hr _ (lt_add_one _)))
  · intro h
    exact ⟨U,hseq,hl,(hr _ (lt_add_one _)).trans h.symm,hU⟩


/-- The graph checks the formula, exact free domain, and canonical value
list length. No assignment may include an irrelevant name. -/
def closingGraph : ArithmeticSemisentence 3 :=
  “z s a. ∃ t, ∃ n, ∃ i, ∃ m, ∃ k,
    !rawTokensGraph t s ∧ !lhDef n t ∧ i+1=n ∧ !completePacketGraph s n ∧
    !sortGraph 2 t i ∧ !endpointGraph 1 t i ∧ !maskGraph m t i ∧
    !rankGraph k m (t+1) ∧ !seqDef a ∧ !lhDef k a ∧ !outGraph z s n i m a”

def Legal (s a i : V) : Prop :=
  let t := rawTokens s
  i+1=EA.lh t ∧ sort t i=2 ∧ endpoint t i=1 ∧ EA.Seq a ∧
    EA.lh a=rankBefore (maskOf t i) (t+1)

noncomputable def close (s a i : V) : V :=
  let t := rawTokens s
  replacementWord t i (width s a) (tokenWord s (log s) (EA.lh t))
    (replacements (maskOf t i) a) (tokenWord_local ..) (replacements_local ..)

theorem out_is_close {s a i : V} (he : endpoint (rawTokens s) i=1) :
    out s (EA.lh (rawTokens s)) i (maskOf (rawTokens s) i) a i = close s a i := by
  let t := rawTokens s
  let n := EA.lh t
  let m := maskOf t i
  have hl : lowRow t i=0 := by simp [lowRow,t,he]
  unfold close replacementWord
  dsimp only
  change out s n i m a i=scanPrefix (width s a)
    (shiftedPiece (lowRow t i) (selected t i (tokenWord s (log s) n) (replacements m a)))
    _ (i-lowRow t i+1)
  simp only [hl,tsub_zero]
  have eq := prefix_congr (width s a)
    (shiftedPiece_local (0:V) (selected_local t i (tokenWord_local s (log s) n)
      (replacements_local m a))) (piece_local s n i m a) (i+1) (fun j _ => by
        simp only [shiftedPiece,add_zero]; rfl)
  rw [eq]
  simp [scanPrefix,show i+1≠0 from (zero_le.trans_lt (lt_add_one i)).ne.symm,out]

theorem closingGraph_exact (v : Fin 3 → V) :
    (V ⊧/v closingGraph) ↔ ∃ i, Legal (v 1) (v 2) i ∧ v 0=close (v 1) (v 2) i := by
  let s := v 1
  let a := v 2
  let z := v 0
  let t := rawTokens s
  let n := EA.lh t
  have read : (V ⊧/v closingGraph) ↔
      ∃ i, i+1=n ∧ RawComplete s n ∧ sort t i=2 ∧ endpoint t i=1 ∧
       EA.Seq a ∧ EA.lh a=rankBefore (maskOf t i) (t+1) ∧
        (V ⊧/![z,s,n,i,maskOf t i,a] outGraph) := by
    simp [closingGraph,rawTokensGraph_spec,EA.lh_defined.iff,completePacketGraph_spec,
      sortGraph_spec,endpointGraph_spec,maskGraph_eq,rankGraph_spec,EA.seq_defined.iff,
      s,a,z,t,n,outGraph_read,eq_comm,and_assoc]
  rw [read]
  constructor
  · rintro ⟨i,hi,hr,hs,he,ha,hk,hz⟩
    have hlt : i<n := hi ▸ lt_add_one i
    exact ⟨i,⟨hi,hs,he,ha,hk⟩,((outGraph_spec ![z,s,n,i,maskOf t i,a] hr hlt).mp hz).trans
      (out_is_close he)⟩
  · rintro ⟨i,⟨hi,hs,he,ha,hk⟩,hz⟩
    change i+1=n at hi
    have hlt : i<n := hi ▸ lt_add_one i
    have hr := complete_of_nonempty (zero_le.trans_lt hlt)
    exact ⟨i,hi,hr,hs,he,ha,hk,(outGraph_spec ![z,s,n,i,maskOf t i,a] hr hlt).mpr
      (hz.trans (out_is_close he).symm)⟩

theorem close_unique {s a i : V} (h : Legal s a i) :
    ∃! z, V ⊧/![z,s,a] closingGraph := by
  refine ⟨close s a i, (closingGraph_exact _).mpr ⟨i,h,rfl⟩,?_⟩
  intro z hz
  obtain ⟨j,hj,eq⟩ := (closingGraph_exact ![z,s,a]).mp hz
  have hji : j=i := add_right_cancel (hj.1.trans h.1.symm)
  rwa [hji] at eq

end TruthLib.EAPaperInstanceGraphClosing
