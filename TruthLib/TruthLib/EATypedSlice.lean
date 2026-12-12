import TruthLib.EALexicalSlice

/-! A contained accepted subtree survives lexical slicing. This direction
cannot be inferred from the forward embedding lemma alone. -/
namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EAPaperLeafChildGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem endLeaf {s i : V} (h : arity s i = 0) :
    endpoint s i = i+1 := EAPrefixEndpoints.endpoint_leaf arity arity_locallyDelta0 h

private theorem endUnary {s i : V} (h : arity s i = 1) (hi : 0 < i) :
    endpoint s i = endpoint s (left s i) :=
  EAPrefixEndpoints.endpoint_unary arity arity_locallyDelta0 h hi

private theorem endBinary {s i : V} (h : arity s i = 2) (hi : 0 < i)
    (hu : 1 < endpoint s (left s i)) : endpoint s i = endpoint s (right s i) :=
  EAPrefixEndpoints.endpoint_binary arity arity_locallyDelta0 h hi hu

theorem TokenEmbedding.reflectSubtree {s t d : V} (h : TokenEmbedding s t d) :
    ∀ i < EA.lh s, sort t (d+i) ≠ 0 → d < endpoint t (d+i) →
      sort s i = sort t (d+i) ∧ d+endpoint s i = endpoint t (d+i) := by
  let P (i : V) := i < EA.lh s → sort t (d+i) ≠ 0 → d < endpoint t (d+i) →
    sort s i = sort t (d+i) ∧ d+endpoint s i = endpoint t (d+i)
  have hP : LocallyDelta0Pred P := by
    let v := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let c (a : V) := LocallyDelta0Function.const (k := 1) a
    let sh := LocallyDelta0Function.add.comp₂ (c d) v
    let s₀ := sort_locallyDelta0.comp₂ (c s) v
    let s₁ := sort_locallyDelta0.comp₂ (c t) sh
    let e₀ := endpoint_locallyDelta0.comp₂ (c s) v
    let e₁ := endpoint_locallyDelta0.comp₂ (c t) sh
    exact (LocallyDelta0.lt v (c (EA.lh s))).imp ((LocallyDelta0.eq s₁ (c 0)).not.imp
      ((LocallyDelta0.lt (c d) e₁).imp
        ((LocallyDelta0.eq s₀ s₁).and (LocallyDelta0.eq (LocallyDelta0Function.add.comp₂ (c d) e₀) e₁))))
  apply LocallyDelta0Pred.order_induction hP
  intro i ih hi hs hd
  have ha := (h.arity_eq hi).symm
  have ht := (h.tag_eq hi).symm
  have shift_left (hp : 0 < i) : left t (d+i) = d+left s i :=
    add_tsub_assoc_of_le (pos_iff_one_le.mp hp) d
  rcases sort_branch hs with h0 | h1 | h2
  · rw [h0] at ha
    refine ⟨(sort_leaf ha).trans (sort_leaf h0).symm,?_⟩
    rw [endLeaf ha,
      endLeaf h0,add_assoc]
  · obtain ⟨hp,h1,hl⟩ := h1
    have hsEnd := endUnary h1 hp
    have hdL := hsEnd ▸ hd
    have hi0 : 0 < i := by
      by_contra nz
      have he : i=0 := le_antisymm (le_of_not_gt nz) zero_le
      have hd0 : 0 < d := by simpa only [he,add_zero] using hp
      have hh := hdL.trans_le (endpoint_le t (left t (d+i)))
      rw [he,add_zero] at hh
      change d < d-1+1 at hh
      rw [sub_add_self_of_le (pos_iff_one_le.mp hd0)] at hh
      exact (_root_.lt_irrefl _) hh
    have sh := shift_left hi0
    have hlt : left s i < i := left_lt hi0
    have hL := ih _ hlt (hlt.trans hi) (sh ▸ hl) (sh ▸ hdL)
    rw [h1] at ha
    constructor
    · rw [sort_recur s i,sort_recur t (d+i),ha,h1,ht,sh,hL.1]
      simp [sortStep,hi0.ne',hp.ne']
    · rw [endUnary ha hi0,
        hsEnd,sh,hL.2]
  · obtain ⟨hp,h2,hu,hl,hr⟩ := h2
    have hsEnd := endBinary h2 hp hu
    have hdR := hsEnd ▸ hd
    have hsum : (right t (d+i)+1)+1 = endpoint t (left t (d+i)) := by
      rw [add_assoc,one_add_one_eq_two]
      apply sub_add_self_of_le
      rw [← one_add_one_eq_two]
      exact lt_iff_succ_le.mp hu
    have hm : d ≤ right t (d+i) :=
      lt_succ_iff_le.mp (hdR.trans_le (endpoint_le t (right t (d+i))))
    have hdL : d < endpoint t (left t (d+i)) := by
      rw [← hsum]
      exact hm.trans_lt ((lt_add_one _).trans (lt_add_one _))
    have hi0 : 0 < i := by
      have HH : d < d+i := hm.trans_lt (right_lt hp hu)
      exact pos_iff_ne_zero.mpr (fun h => (_root_.lt_irrefl _) (by simpa only [h,add_zero] using HH))
    have sh := shift_left hi0
    have hlt : left s i < i := left_lt hi0
    have hL := ih _ hlt (hlt.trans hi) (sh ▸ hl) (sh ▸ hdL)
    have hUL : d+endpoint s (left s i) = endpoint t (left t (d+i)) := by
      rw [sh,hL.2]
    have hL2 : 1 < endpoint s (left s i) := by
      have H : d+1 < (right t (d+i)+1)+1 :=
        (add_le_add_left hm 1).trans_lt (lt_add_one _)
      rw [hsum,← hUL] at H
      exact lt_of_add_lt_add_left H
    have shr : right t (d+i) = d+right s i := by
      unfold right
      rw [← hUL,add_tsub_assoc_of_le]
      rw [← one_add_one_eq_two]
      exact lt_iff_succ_le.mp hL2
    have hrt : right s i < i := right_lt hi0 hL2
    have hR := ih _ hrt (hrt.trans hi) (shr ▸ hr) (shr ▸ hdR)
    rw [h2] at ha
    constructor
    · rw [sort_recur s i,sort_recur t (d+i),ha,h2,ht,sh,shr,hL.1,hR.1]
      have hu' := sh ▸ hu
      simp [sortStep,hi0.ne',hp.ne',hu',hL2]
    · rw [endBinary ha hi0 hL2,
        hsEnd,shr,hR.2]

end TruthLib.EATypedPrefix
