import TruthLib.EAClosingFusionUnary

namespace TruthLib.EAClosingFusion
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EATypedPrefix EAFieldLexer EALiteralSubstitution EAWordScan
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem suffix_emb {a b c d : V} (h : TokenEmbedding a b d) (g : TokenEmbedding b c 0) :
    TokenEmbedding a c d := by
  refine ⟨h.1,g.2.1,?_⟩
  intro i hi
  obtain ⟨k,e⟩ := h.2.2 i hi
  obtain ⟨l,f⟩ := g.2.2 _ k
  simp only [zero_add] at l f
  exact ⟨l,f.trans e⟩

theorem act_binary {h p q u v t k W : V} (hh : HeadPacket h 2 t)
    (hp : ParsedPacket p u k) (hq : ParsedPacket q v k) (hk : k≠0)
    (hW : h≤Exp.exp W) (r : V → V) (hr : LocallyDelta0Function₁ r) :
    act W (append h (append p q)) (1+(u+v)) r hr =
      append h (append (act W p u r hr) (act W q v r hr)) := by
  let m := u+v
  let b := append p q
  let s := append h b
  let a := tokenize s (log s) (1+m)
  let tok := tokenWord s (log s) (1+m)
  have hb := rawConcat_complete hp.1 hq.1
  obtain ⟨ep,eq⟩ := rawConcat_embeddings hp.1 hq.1
  obtain ⟨eh,eb⟩ := rawConcat_embeddings hh.1 hb
  have hpA := suffix_emb ep eb
  have hqA := suffix_emb eq eb
  have hi : (0:V)<EA.lh (tokenize h (log h) 1) := by rw [(tokenize_table ..).2]; simp
  have ha : arity a m=2 := by simpa only [add_zero] using (eh.arity_eq hi).trans hh.2.1
  have hhead : tok m=h := by simpa only [add_zero,token_singleton hh.1] using concat_token_left hh.1 hb (i:=0) (by simp)
  have hL0 : u-1 < EA.lh (tokenize p (log p) u) := by rw [(tokenize_table ..).2]; exact pred_lt_self_of_pos hp.2.1
  have hR0 : v-1 < EA.lh (tokenize q (log q) v) := by rw [(tokenize_table ..).2]; exact pred_lt_self_of_pos hq.2.1
  have hL := hpA.subtree _ hL0 (hp.2.2.2.symm ▸ hk)
  have hR := hqA.subtree _ hR0 (hq.2.2.2.symm ▸ hk)
  have iL : v+(u-1)=m-1 := by unfold m; rw [add_comm u v,add_tsub_assoc_of_le (pos_iff_one_le.mp hp.2.1)]
  have heL : endpoint a (left a m)=v+1 := by simpa only [iL,left,hp.2.2.1] using hL.2
  have iR : right a m=v-1 := by unfold right; rw [heL,←one_add_one_eq_two,add_tsub_add_eq_tsub_right]
  have hu : 1<endpoint a (left a m) := heL ▸ lt_iff_succ_le.mpr (add_le_add_left (pos_iff_one_le.mp hq.2.1) 1)
  have eqL : sort a (left a m)=k := by simpa only [iL,left] using hL.1.trans hp.2.2.2
  have hkL : sort a (left a m)≠0 := eqL.symm ▸ hk
  have eqR : sort a (right a m)=k := by rw [iR]; simpa only [zero_add] using hR.1.trans hq.2.2.2
  have hkR : sort a (right a m)≠0 := eqR.symm ▸ hk
  have hnon : tag a m≠9 ∧ tag a m≠10 := by rcases binary_tags ha with h|h|h|h|h <;> simp [h]
  have hidx : 1+m-1=m := by rw [add_comm,add_tsub_cancel_right]
  have hpos : 0<m := zero_le.trans_lt (lt_add_of_pos_right u hq.2.1)
  change replacementWord a (1+m-1) W tok r (tokenWord_local ..) hr=_
  rw [hidx,replacementWord_binary hpos ha hu (nonvar (Or.inr ha)) hnon hkL hkR _ _ (hhead.symm ▸ And.intro hh.1.1 hW),hhead]
  have tL (j : V) (hj : j<u) : tok (v+j)=tokenWord p (log p) u j := by
    have hv : v+j<m := by unfold m; rw [add_comm u v]; exact add_lt_add_right hj v
    exact (concat_token_right hh.1 hb hv).trans (concat_token_left hp.1 hq.1 hj)
  have tR (j : V) (hj : j<v) : tok (0+j)=tokenWord q (log q) v j := by
    rw [zero_add]; exact (concat_token_right hh.1 hb (hj.trans_le le_add_self)).trans (concat_token_right hp.1 hq.1 hj)
  have l := act_embedding hp hk hpA tL W r hr
  have q' := act_embedding hq hk hqA tR W r hr
  congr 2
  · simpa only [iL,left,a,tok,s,b,m] using l
  · rw [iR]
    simpa only [zero_add,a,tok,s,b,m] using q'

end TruthLib.EAClosingFusion
