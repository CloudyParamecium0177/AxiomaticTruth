import TruthLib.EAPaperRawConstructorCuts

namespace TruthLib.EAPaperRawConstructorCuts
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperLeafChildGraph TruthLib.EAFieldLexer TruthLib.EAStrings
open TruthLib.EAPaperRawCT TruthLib.EAFixedGraphWords TruthLib.EAFixedGraphDisquotation
open TruthLib.EATypedPrefix TruthLib.EAWordConstructors TruthLib.EACanonicalDenseRead
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EASatisfactionTransfer
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

set_option maxHeartbeats 1200000 in
theorem binary_geometry {p q id u v k : V} (hu : ParsedPacket p u k)
    (hv : ParsedPacket q v k) (h : HeadPacket (fixedToken id) 2 id) (hk : k≠0) :
    let z := fork id p q
    let s := rawTokens z
    let i := u+v
    let n := 1+i
    n = EA.lh s ∧ tag s i=id ∧
    endpoint s (left s i)=v+1 ∧ right s i=v-1 ∧ endpoint s (right s i)=1 ∧
    (∀ e, k=1 → EATypedTermValues.value s e (left s i)=wordValue p e ∧
      EATypedTermValues.value s e (right s i)=wordValue q e) := by
  let m := u+v
  let b := append p q
  let s := tokenize b (log b) m
  let f := append (fixedToken id) b
  let t := tokenize f (log f) (1+m)
  have hf : fork id p q = f := by unfold fork; rw [append_assoc h.1.1 hu.1.1 hv.1.1]
  have hb := rawConcat_complete hu.1 hv.1
  have ht := rawConcat_complete h.1 hb
  have ht' : rawTokens (fork id p q) = t := by rw [hf,rawTokens_of_complete ht]
  dsimp only
  rw [ht']
  obtain ⟨hL,hR⟩ := rawConcat_embeddings hu.1 hv.1
  obtain ⟨hH,hS⟩ := rawConcat_embeddings h.1 hb
  have hu' : u-1 < EA.lh (tokenize p (log p) u) := by rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hu.2.1
  have hv' : v-1 < EA.lh (tokenize q (log q) v) := by rw [(tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hv.2.1
  have hh : (0:V) < EA.lh (tokenize (fixedToken id) (log (fixedToken id)) 1) := by rw [(tokenize_table _ _ _).2]; simp
  have hm : 0 < m := zero_le.trans_lt (lt_add_of_pos_right _ hv.2.1)
  have hl : v+(u-1) = m-1 := by unfold m; rw [add_comm u v,add_tsub_assoc_of_le (pos_iff_one_le.mp hu.2.1)]
  have hl' : m-1 < EA.lh s := by rw [show EA.lh s=m from (tokenize_table _ _ _).2]; exact pred_lt_self_of_pos hm
  have hr' : v-1 < EA.lh s := by rw [show EA.lh s=m from (tokenize_table _ _ _).2]; exact (pred_lt_self_of_pos hv.2.1).trans_le le_add_self
  have huNE : sort (tokenize p (log p) u) (u-1) ≠ 0 := hu.2.2.2.symm ▸ hk
  have hvNE : sort (tokenize q (log q) v) (v-1) ≠ 0 := hv.2.2.2.symm ▸ hk
  have hls : sort s (m-1)=k := by simpa [s,b,m,hl,hu.2.2.2] using (hL.subtree _ hu' huNE).1
  have hrs : sort s (v-1)=k := by simpa [s,b,m,hv.2.2.2,zero_add] using (hR.subtree _ hv' hvNE).1
  have hel : endpoint s (m-1)=v+1 := by
    simpa [s,b,m,hl,hu.2.2.1] using (hL.subtree _ hu' huNE).2
  have hel' : endpoint t (left t m)=v+1 := by
    exact (by simpa only [zero_add] using (hS.subtree _ hl' (hls.symm ▸ hk)).2 :
      endpoint t (m-1)=endpoint s (m-1)).trans hel
  have hright : right t m=v-1 := by unfold right; rw [hel',← one_add_one_eq_two,add_tsub_add_eq_tsub_right]
  have her : endpoint s (v-1)=1 := by
    simpa [s,b,m,zero_add,hv.2.2.1] using (hR.subtree _ hv' hvNE).2
  refine ⟨(tokenize_table _ _ _).2.symm,?_,hel',hright,?_,?_⟩
  · simpa [t,f,add_zero] using (hH.tag_eq hh).trans h.2.2
  · rw [hright]
    exact (by simpa only [zero_add] using (hS.subtree _ hr' (hrs.symm ▸ hk)).2 :
      endpoint t (v-1)=endpoint s (v-1)).trans her
  · intro e hOne
    rw [hOne] at hls hrs
    rw [hright]
    constructor
    · rw [wordValue_root hu.1]
      have hz := hL.termValue_typed e (u-1) hu' (hu.2.2.2.trans hOne)
      have hz' := hS.termValue_typed e (m-1) hl' hls
      exact (by simpa only [zero_add] using hz' :
        EATypedTermValues.value t e (m-1) = EATypedTermValues.value s e (m-1)).trans
        (by simpa [s,b,m,hl] using hz)
    · rw [wordValue_root hv.1]
      have hz := hR.termValue_typed e (v-1) hv' (hv.2.2.2.trans hOne)
      have hz' := hS.termValue_typed e (v-1) hr' hrs
      exact (by simpa only [zero_add] using hz' :
        EATypedTermValues.value t e (v-1) = EATypedTermValues.value s e (v-1)).trans
        (by simpa only [s,b,m,zero_add] using hz)

end TruthLib.EAPaperRawConstructorCuts
