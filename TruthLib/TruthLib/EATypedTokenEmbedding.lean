import TruthLib.EAParsedIntervals
import TruthLib.EALexicalConcatenation

namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EAStrings

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Token rows read through an unchanged contiguous window. -/
def TokenEmbedding (s t d : V) : Prop :=
  EA.Seq s ∧ EA.Seq t ∧ ∀ i < EA.lh s,
    d+i < EA.lh t ∧ EA.znth t (d+i) = EA.znth s i

theorem TokenEmbedding.tag_eq {s t d i : V} (h : TokenEmbedding s t d) (hi : i < EA.lh s) :
    tag t (d+i) = tag s i := by unfold tag; rw [(h.2.2 i hi).2]

theorem TokenEmbedding.arity_eq {s t d i : V} (h : TokenEmbedding s t d) (hi : i < EA.lh s) :
    arity t (d+i) = arity s i := by
  have hn : name t (d+i) = name s i := by unfold name; rw [(h.2.2 i hi).2]
  simp [arity,h.1,h.2.1,hi.not_ge,(h.2.2 i hi).1.not_ge,h.tag_eq hi,hn]

private theorem left_shift {s t d i : V} (hi : 0 < i) :
    left t (d+i) = d+left s i :=
  add_tsub_assoc_of_le (pos_iff_one_le.mp hi) d

private theorem end_leaf {s i : V} (h : arity s i = 0) : endpoint s i = i+1 :=
  EAPrefixEndpoints.endpoint_leaf arity arity_locallyDelta0 h

private theorem end_unary {s i : V} (h : arity s i = 1) (hi : 0 < i) :
    endpoint s i = endpoint s (left s i) :=
  EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 h hi

private theorem end_binary {s i : V} (h : arity s i = 2) (hi : 0 < i)
    (hu : 1 < endpoint s (left s i)) : endpoint s i = endpoint s (right s i) :=
  EAPrefixEndpoints.endpoint_binary arity arity_locallyDelta0 h hi hu

/-- Every accepted source subtree is still accepted in a lexical token
window, with the exact same sort and precisely the shifted endpoint. -/
theorem TokenEmbedding.subtree {s t d : V} (h : TokenEmbedding s t d) :
    ∀ i < EA.lh s, sort s i ≠ 0 →
      sort t (d+i) = sort s i ∧ endpoint t (d+i) = d+endpoint s i := by
  have hP : LocallyDelta0Pred fun i : V => i < EA.lh s → sort s i ≠ 0 →
      sort t (d+i) = sort s i ∧ endpoint t (d+i) = d+endpoint s i := by
    let v := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let c (a : V) := LocallyDelta0Function.const (k := 1) a
    let sh := LocallyDelta0Function.add.comp₂ (c d) v
    let s₀ := sort_locallyDelta0.comp₂ (c s) v
    let s₁ := sort_locallyDelta0.comp₂ (c t) sh
    let e₀ := endpoint_locallyDelta0.comp₂ (c s) v
    let e₁ := endpoint_locallyDelta0.comp₂ (c t) sh
    exact (LocallyDelta0.lt v (c (EA.lh s))).imp ((LocallyDelta0.eq s₀ (c 0)).not.imp
      ((LocallyDelta0.eq s₁ s₀).and (LocallyDelta0.eq e₁ (LocallyDelta0Function.add.comp₂ (c d) e₀))))
  apply LocallyDelta0Pred.order_induction hP
  intro i ih hi hs
  have ha := h.arity_eq hi
  have ht := h.tag_eq hi
  rcases sort_branch hs with hz | h₁ | h₂
  · rw [hz] at ha
    refine ⟨(sort_leaf ha).trans (sort_leaf hz).symm,?_⟩
    rw [end_leaf ha,
      end_leaf hz,add_assoc]
  · obtain ⟨hi₀,hx,hl⟩ := h₁
    have hpos : 0 < d+i := zero_le.trans_lt (lt_add_of_pos_right d hi₀)
    have hL := ih _ (left_lt hi₀) ((left_lt hi₀).trans hi) hl
    have hShift : left t (d+i) = d+left s i := left_shift hi₀
    rw [hx] at ha
    constructor
    · rw [sort_recur t (d+i),sort_recur s i,ha,hx,ht,hShift,hL.1]
      simp [sortStep,hpos.ne',hi₀.ne']
    · rw [end_unary ha hpos,
        end_unary hx hi₀,hShift,hL.2]
  · obtain ⟨hi₀,hx,hu,hl,hr⟩ := h₂
    have hpos : 0 < d+i := zero_le.trans_lt (lt_add_of_pos_right d hi₀)
    have hL := ih _ (left_lt hi₀) ((left_lt hi₀).trans hi) hl
    have hR := ih _ (right_lt hi₀ hu) ((right_lt hi₀ hu).trans hi) hr
    have hSL : left t (d+i) = d+left s i := left_shift hi₀
    have hE : endpoint t (left t (d+i)) = d+endpoint s (left s i) := by rw [hSL,hL.2]
    have huT : 1 < endpoint t (left t (d+i)) := by rw [hE]; exact hu.trans_le le_add_self
    have hSR : right t (d+i) = d+right s i := by
      unfold right
      rw [hE,add_tsub_assoc_of_le]
      rw [← one_add_one_eq_two]
      exact lt_iff_succ_le.mp hu
    rw [hx] at ha
    constructor
    · rw [sort_recur t (d+i),sort_recur s i,ha,hx,ht,hE,hSL,hSR,hL.1,hR.1]
      simp [sortStep,hpos.ne',hi₀.ne',hu,hu.trans_le (show endpoint s (left s i) ≤ d+endpoint s (left s i) from le_add_self)]
    · rw [end_binary ha hpos huT,
        end_binary hx hi₀ hu,hSR,hR.2]

theorem rawConcat_embeddings {p q u v : V} (hp : RawComplete p u) (hq : RawComplete q v) :
    TokenEmbedding (tokenize p (log p) u)
      (tokenize (append p q) (log (append p q)) (u+v)) v ∧
    TokenEmbedding (tokenize q (log q) v)
      (tokenize (append p q) (log (append p q)) (u+v)) 0 := by
  let t := append p q
  let cs := tokenize t (log t) (u+v)
  have hcs : EA.Seq cs ∧ EA.lh cs = u+v := tokenize_table _ _ _
  have hLs : EA.Seq (tokenize p (log p) u) ∧ EA.lh (tokenize p (log p) u) = u :=
    tokenize_table _ _ _
  have hRs : EA.Seq (tokenize q (log q) v) ∧ EA.lh (tokenize q (log q) v) = v :=
    tokenize_table _ _ _
  obtain ⟨hL,hR⟩ := rawConcat_rows hp hq
  constructor
  · refine ⟨hLs.1,hcs.1,?_⟩
    intro i hi
    rw [hLs.2] at hi
    have hvi : v+i < u+v := by simpa [add_comm] using add_lt_add_left hi v
    refine ⟨hcs.2.symm ▸ hvi,?_⟩
    have he : u+v-1-(v+i) = u-1-i := by
      rw [tsub_tsub,tsub_tsub,show (1:V)+(v+i) = v+(1+i) from by ring,
        add_comm u v,add_tsub_add_eq_tsub_left]
    have hj : u-1-i < u := lt_of_le_of_lt tsub_le_self (pred_lt_self_of_pos (zero_le.trans_lt hi))
    rw [tokenize_entry hvi,tokenize_entry hi,he,hL _ hj,pi₂_pair]
  · refine ⟨hRs.1,hcs.1,?_⟩
    intro i hi
    rw [hRs.2] at hi
    have hiv : i < u+v := hi.trans_le le_add_self
    refine ⟨by rw [hcs.2,zero_add]; exact hiv,?_⟩
    have hvo : (1:V) ≤ v := pos_iff_one_le.mp (zero_le.trans_lt hi)
    have hvSub : i ≤ v-1 := by
      have h' : i < (v-1)+1 := (sub_add_self_of_le hvo).symm ▸ hi
      exact lt_succ_iff_le.mp h'
    have he : u+v-1-i = u+(v-1-i) := by
      rw [add_tsub_assoc_of_le hvo,add_tsub_assoc_of_le hvSub]
    have hj : v-1-i < v := lt_of_le_of_lt tsub_le_self (pred_lt_self_of_pos (zero_le.trans_lt hi))
    rw [zero_add,tokenize_entry hiv,tokenize_entry hi,he,hR _ hj,pi₂_pair]

end TruthLib.EATypedPrefix
