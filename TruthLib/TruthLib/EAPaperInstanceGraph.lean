import TruthLib.EABinderWord
import TruthLib.EAPaperLeafChildGraph
import TruthLib.EALiteralSubstitution
import TruthLib.EASuccessorNumeralGraph
/-! The fixed J table reads the parent literally, does not identify names
of the same value, and substitutes in the scope of the child only. -/
set_option linter.unusedSimpArgs false
namespace TruthLib.EAPaperInstanceGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAPaperLeafChildGraph EAWordScan
open scoped Classical

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def cursorGraph : ArithmeticSemisentence 4 :=
  “z s m j. ∃ T, ∃ u, !lexTableGraph T s m (j+1) ∧ !znthDef u T j ∧ !pi₁Def z u”

theorem cursorGraph_spec (v : Fin 4 → V) :
    (V ⊧/v cursorGraph) ↔ v 0 = cursor (v 1) (v 2) (v 3) := by
  simp [cursorGraph,lexTableGraph_spec,EA.znth_defined.iff,pi₁_defined.iff,
    lexTable_entry (lt_add_one (v 3)),cursor]

def beginGraph : ArithmeticSemisentence 4 :=
  “z s m j. (j=0 ∧ z=0) ∨ (j≠0 ∧ ∃ k, !subDef k j 1 ∧ !cursorGraph z s m k)”

theorem beginGraph_spec (v : Fin 4 → V) :
    (V ⊧/v beginGraph) ↔ v 0 = beginToken (v 1) (v 2) (v 3) := by
  by_cases h : v 3 = 0 <;> simp [beginGraph,beginToken,h,sub_defined.iff,cursorGraph_spec]

def tokenGraph : ArithmeticSemisentence 5 :=
  “z s m n i. ∃ j, ∃ a, ∃ b, ∃ w, ∃ p, ∃ h, !subDef j n (i+1) ∧
    !beginGraph a s m j ∧ !cursorGraph b s m j ∧ !subDef w b a ∧
    !frontFieldGraph p s m a w ∧ !expDef h w ∧ z=h+p”

theorem tokenGraph_spec (v : Fin 5 → V) :
    (V ⊧/v tokenGraph) ↔ v 0 = tokenWord (v 1) (v 2) (v 3) (v 4) := by
  simp [tokenGraph,sub_defined.iff,beginGraph_spec,cursorGraph_spec,frontFieldGraph_spec,
    EA.exp_defined_deltaZero.iff,tokenWord,block,tsub_tsub,add_comm (v 4) 1]

def freeOccurrenceGraph : ArithmeticSemisentence 4 :=
  “t d i x. !treeGraph t d i ∧ !tagGraph 1 t i ∧ !nameGraph x t i ∧
    ∀ k ≤ d, !treeGraph t d k → !treeGraph t k i → ¬ !binderAtGraph t k x”

theorem freeOccurrenceGraph_spec (v : Fin 4 → V) :
    (V ⊧/v freeOccurrenceGraph) ↔ FreeOcc (v 0) (v 1) (v 2) (v 3) := by
  simp [freeOccurrenceGraph,treeGraph_spec,tagGraph_spec,nameGraph_spec,binderAtGraph_spec,
    FreeOcc,Uncaptured,eq_comm]

/-- Emit the supplied word exactly at a free occurrence of x; preserve every
bit of the old token elsewhere. -/
noncomputable def piece (s n d x w i : V) : V :=
  if FreeOcc (rawTokens s) d i x ∧ 0 < w then w else tokenWord s (log s) n i

theorem piece_local (s n d x w : V) : LocallyDelta0Function₁ (piece s n d x w) :=
  LocallyDelta0Function.ite ((freeOcc_comp (.const _) (.const d) (.var 0) (.const x)).and
    (LocallyDelta0.lt (.const 0) (.const w))) (.const w) (tokenWord_local s (log s) n)

def pieceGraph : ArithmeticSemisentence 7 :=
  “z s n d x w i. ∃ t, ∃ m, !rawTokensGraph t s ∧ !logDef m s ∧
    ((!freeOccurrenceGraph t d i x ∧ 0<w ∧ z=w) ∨
      (¬(!freeOccurrenceGraph t d i x ∧ 0<w) ∧ !tokenGraph z s m n i))”

theorem pieceGraph_spec (v : Fin 7 → V) :
    (V ⊧/v pieceGraph) ↔ v 0 = piece (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  by_cases h : FreeOcc (rawTokens (v 1)) (v 3) (v 6) (v 4) <;> by_cases h0 : v 5 = 0 <;>
    simp [pieceGraph,rawTokensGraph_spec,log_defined.iff,freeOccurrenceGraph_spec,
      tokenGraph_spec,piece,h,h0, pos_iff_ne_zero]

noncomputable def width (s w : V) : V := (log s+1)+(log w+1)

theorem piece_bounds {s n : V} (h : RawComplete s n) (d x w : V) {i : V} (hi : i<n) :
    0 < piece s n d x w i ∧ piece s n d x w i ≤ Exp.exp (width s w) := by
  unfold piece
  split
  · rename_i hw
    exact ⟨hw.2,(code_lt hw.2).le.trans (EA.exp_monotone_le.mpr le_add_self)⟩
  · obtain ⟨hp,hb⟩ := tokenWord_bound h.2 hi
    exact ⟨hp,hb.trans (EA.exp_monotone_le.mpr le_self_add)⟩

noncomputable def out (s n d x w i : V) : V :=
  scan (width s w) (piece s n d x w) (piece_local s n d x w) i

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

def closedTermGraph : ArithmeticSemisentence 1 :=
  “w. ∃ t, ∃ n, ∃ i, !rawTokensGraph t w ∧ !lhDef n t ∧ i+1=n ∧
    !sortGraph 1 t i ∧ !endpointGraph 1 t i ∧ ¬ !openAtGraph t i”

def ClosedWitness (w : V) : Prop :=
  ∃ i, let t := rawTokens w
       i+1=EA.lh t ∧ sort t i=1 ∧ endpoint t i=1 ∧ ¬∃ x, FreeSlot t i x

theorem closedTermGraph_spec (v : Fin 1 → V) :
    (V ⊧/v closedTermGraph) ↔ ClosedWitness (v 0) := by
  simp [closedTermGraph,ClosedWitness,rawTokensGraph_spec,EA.lh_defined.iff,
    sortGraph_spec,endpointGraph_spec,openAtGraph_spec,eq_comm]

/-- The parent is closed and is a quantifier.  Its body occupies all token
rows up to its left child, not the row of the root binder itself. -/
def instanceGraph : ArithmeticSemisentence 3 :=
  “s w z. ∃ t, ∃ n, ∃ i, ∃ d, ∃ x, ∃ tag,
    !closedRootGraph s t n i ∧ !completePacketGraph s n ∧ !tagGraph tag t i ∧
    (tag=9 ∨ tag=10) ∧ !leftGraph d t i ∧ !nameGraph x t i ∧ !outGraph z s n d x w”

def Instance (s w z : V) : Prop :=
  ∃ i, let t := rawTokens s
       ClosedRoot s i ∧ RawComplete s (EA.lh t) ∧ (tag t i=9 ∨ tag t i=10) ∧
       z=out s (EA.lh t) (left t i) (name t i) w (left t i)

theorem instanceGraph_spec (v : Fin 3 → V) :
    (V ⊧/v instanceGraph) ↔ Instance (v 0) (v 1) (v 2) := by
  let s := v 0
  let w := v 1
  let z := v 2
  let t := rawTokens s
  let n := EA.lh t
  have read : (V ⊧/v instanceGraph) ↔
      ∃ i, ClosedRoot s i ∧ RawComplete s n ∧ (tag t i=9 ∨ tag t i=10) ∧
        (V ⊧/![z,s,n,left t i,name t i,w] outGraph) := by
    simp [instanceGraph,ClosedRoot,closedRootGraph_spec,completePacketGraph_spec,
      tagGraph_spec,leftGraph_spec,nameGraph_spec,numeral_eq_natCast,and_assoc,s,t,n,w,z,eq_comm,outGraph_read]
  rw [read]
  constructor <;> rintro ⟨i,hc,hr,ht,hz⟩
  · have hi : left t i < n := by
      have : i+1=n := hc.1
      rw [←this]; exact (tsub_le_self : i-1 ≤ i).trans_lt (lt_add_one i)
    exact ⟨i,hc,hr,ht,(outGraph_spec ![z,s,n,left t i,name t i,w] hr hi).mp hz⟩
  · have hi : left t i < n := by
      have : i+1=n := hc.1
      rw [←this]; exact (tsub_le_self : i-1 ≤ i).trans_lt (lt_add_one i)
    exact ⟨i,hc,hr,ht,(outGraph_spec ![z,s,n,left t i,name t i,w] hr hi).mpr hz⟩

def Jterm : ArithmeticSemisentence 3 := “s w z. !closedTermGraph w ∧ !instanceGraph s w z”
def Jnum : ArithmeticSemisentence 3 :=
  “s a z. ∃ w, !EASuccessorNumeral.numeralWordGraph w a ∧ !instanceGraph s w z”

theorem Jterm_spec (v : Fin 3 → V) :
    (V ⊧/v Jterm) ↔ ClosedWitness (v 1) ∧ Instance (v 0) (v 1) (v 2) := by
  simp [Jterm,closedTermGraph_spec,instanceGraph_spec]

theorem Jnum_spec (v : Fin 3 → V) :
    (V ⊧/v Jnum) ↔ Instance (v 0) (EASuccessorNumeral.numeralWord (v 1)) (v 2) := by
  simp [Jnum,EASuccessorNumeral.numeralWordGraph_spec,instanceGraph_spec]

/-- Nonempty lexer output can only have come from a complete raw packet. -/
theorem complete_of_nonempty {s : V} (h : 0 < EA.lh (rawTokens s)) :
    RawComplete s (EA.lh (rawTokens s)) := by
  by_cases hex : ∃ n, RawComplete s n
  · obtain ⟨n,hn⟩ := hex
    rwa [(rawTokens_spec hn).2.1]
  · rw [rawTokens,dite_eq_right hex] at h
    have hz : EA.lh (0:V) = 0 := EA.lh_empty
    rw [hz] at h
    exact (_root_.lt_irrefl _ h).elim

theorem complete_of_closedRoot {s i : V} (hc : ClosedRoot s i) :
    RawComplete s (EA.lh (rawTokens s)) :=
  complete_of_nonempty (hc.1 ▸ (zero_le.trans_lt (lt_add_one i)))

noncomputable def single (x w y : V) : V := if y=x then w else 0
theorem single_local (x w : V) : LocallyDelta0Function₁ (single x w) :=
  LocallyDelta0Function.ite (LocallyDelta0.eq (.var 0) (.const x)) (.const w) (.const 0)

theorem selected_single (s n d x w i : V) :
    selected (rawTokens s) d (tokenWord s (log s) n) (single x w) i = piece s n d x w i := by
  unfold selected single piece
  by_cases he : name (rawTokens s) i = x
  · simp [he]
  · have hnot : ¬FreeOcc (rawTokens s) d i x := fun h => he h.2.2.1
    simp [he,hnot]

/-- Exact identity to the existing general substitution chart, not just
agreement of values or interpretation under a regular truth predicate. -/
theorem out_is_replacementWord {s n d : V} (he : endpoint (rawTokens s) d=1) (x w : V) :
    out s n d x w d =
      replacementWord (rawTokens s) d (width s w) (tokenWord s (log s) n) (single x w)
        (tokenWord_local s (log s) n) (single_local x w) := by
  have hl : lowRow (rawTokens s) d=0 := by simp [lowRow,he]
  unfold replacementWord
  simp only [hl,tsub_zero]
  have eq := prefix_congr (width s w)
    (shiftedPiece_local (0:V) (selected_local (rawTokens s) d (tokenWord_local s (log s) n)
      (single_local x w))) (piece_local s n d x w) (d+1) (fun j _ => by
        simp only [shiftedPiece,add_zero,selected_single])
  rw [eq]
  simp [scanPrefix,show d+1≠0 from (zero_le.trans_lt (lt_add_one d)).ne.symm,out]

/-- The domain is precisely a closed quantifier; completeness of its lexical
scan is a consequence of the nonempty root, not an additional hypothesis. -/
theorem instance_existsUnique {s i : V} (hc : ClosedRoot s i)
    (ht : tag (rawTokens s) i=9 ∨ tag (rawTokens s) i=10) (w : V) :
    ∃! z, Instance s w z := by
  let t := rawTokens s
  let q := out s (EA.lh t) (left t i) (name t i) w (left t i)
  refine ⟨q,⟨i,hc,complete_of_closedRoot hc,ht,rfl⟩,?_⟩
  rintro z ⟨j,hj,_,_,hz⟩
  have eq : j=i := add_right_cancel (hj.1.trans hc.1.symm)
  rwa [eq] at hz


theorem body_endpoint {s i : V} (hc : ClosedRoot s i)
    (ht : tag (rawTokens s) i=9 ∨ tag (rawTokens s) i=10) :
    endpoint (rawTokens s) (left (rawTokens s) i)=1 := by
  let t := rawTokens s
  have hs : EA.Seq t := (rawTokens_spec (complete_of_closedRoot hc)).1
  have hlt : i<EA.lh t := hc.1 ▸ lt_add_one i
  have h9 : ¬(9:V) ≤ 1 := by exact_mod_cast (by decide : ¬(9:ℕ) ≤ 1)
  have h10 : ¬(10:V) ≤ 1 := by exact_mod_cast (by decide : ¬(10:ℕ) ≤ 1)
  have ha : arity t i=1 := by
    rcases ht with h | h
    · change tag t i=9 at h; simp [arity,hs,hlt.not_ge,h,h9]
    · change tag t i=10 at h; simp [arity,hs,hlt.not_ge,h,h10]
  have hne : sort t i≠0 := by rw [show sort t i=2 from hc.2.1]; simp
  have hi : 0<i := by
    rcases sort_branch hne with h | h | h
    · rw [ha] at h; simp at h
    · exact h.1
    · exact h.1
  have eq : endpoint t i=endpoint t (left t i) :=
    EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 ha hi
  exact eq ▸ hc.2.2.1

noncomputable def substituteBody (s i w : V) : V :=
  let t := rawTokens s
  replacementWord t (left t i) (width s w)
    (tokenWord s (log s) (EA.lh t)) (single (name t i) w)
    (tokenWord_local ..) (single_local ..)

theorem Jterm_exact (v : Fin 3 → V) :
    (V ⊧/v Jterm) ↔ ClosedWitness (v 1) ∧
      ∃ i, ClosedRoot (v 0) i ∧ (tag (rawTokens (v 0)) i=9 ∨ tag (rawTokens (v 0)) i=10) ∧
        v 2 = substituteBody (v 0) i (v 1) := by
  rw [Jterm_spec]; apply and_congr_right; intro _
  constructor
  · rintro ⟨i,hc,_,ht,hz⟩
    exact ⟨i,hc,ht,hz.trans (out_is_replacementWord (body_endpoint hc ht) _ _)⟩
  · rintro ⟨i,hc,ht,hz⟩
    exact ⟨i,hc,complete_of_closedRoot hc,ht,hz.trans (out_is_replacementWord (body_endpoint hc ht) _ _).symm⟩

theorem Jnum_exact (v : Fin 3 → V) :
    (V ⊧/v Jnum) ↔ ∃ i, ClosedRoot (v 0) i ∧
      (tag (rawTokens (v 0)) i=9 ∨ tag (rawTokens (v 0)) i=10) ∧
      v 2 = substituteBody (v 0) i (EASuccessorNumeral.numeralWord (v 1)) := by
  rw [Jnum_spec]; constructor
  · rintro ⟨i,hc,_,ht,hz⟩
    exact ⟨i,hc,ht,hz.trans (out_is_replacementWord (body_endpoint hc ht) _ _)⟩
  · rintro ⟨i,hc,ht,hz⟩
    exact ⟨i,hc,complete_of_closedRoot hc,ht,hz.trans (out_is_replacementWord (body_endpoint hc ht) _ _).symm⟩

end TruthLib.EAPaperInstanceGraph
